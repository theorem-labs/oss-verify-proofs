(** * GzM.MRelR0 — the related runs of Gz/GzRead's internals, part 1 of 4 (learnings-courier, 2026-10-21; E0's SOUND, read side)

    gz_load, gz_avail (and, next, gz_look, gz_decomp, gz_fetch, gz_skip, gz_skip_pending, gz_read), on GzM/MRel's
    relation and GzM/MRelO's walker.  A read handle also meets [RK] on the plain side:
    - [in] holds at least [size] bytes (gz_avail's memmove and gz_look's COPY read [0, avail_in) back, and that range
      agrees only if [in_avail] has all avail_in bytes);
    - next_in points into [in];
    - the stream holds no deflate state, and an inflate state only once [size] is set.
    The fresh buffers' lengths come from rh_fresh (GzM/MRel's, with the length).

    zlib 1.4 (B2, 2026-11-12), over        's 1.4 Gz/GzRead:
    - [RK] gains [g_again g = 0]: 1.4's gzungetc goes on after an error when [again] is set, and then writes at
      [out + 2 * size - 1]; a read handle is never stalled here (the read below never fails);
    - NO READ FAILS (GzM/MRel's [Rsysr] says it since B1's 3667a078; [R_c_read1] below): 1.4's gz_fetch returns -1
      from its COPY arm after a gz_load that read some bytes and then failed, with x.have = those bytes and x.next
      NOT set back to [out] (1.4's gz_error keeps x.have).  The window then holds bytes this load never wrote, and
      the two sides' [out] need not agree there.  The instance's read always answers (0, [])
      (GzEq/PDSoundF.RMi_read);
    - gz_error's frames ([R_gz_error_k] ..) also keep [again]; gz_load answers 0 and leaves [again] at 0;
    - gz_avail takes the mode (READ): GzM/MRel's wf_inroom is the read handle's bound since B1's 3667a078.

    minigzip (             S1, 2026-11-12), over S2's g7 Gz/GzRead: the two "no read fails" items above are the
    donor's (gzio's instance never fails a read).  Here a read MAY answer an errno, never EAGAIN (GzM/MRel's
    [Rsysr]; minigzip's read(fd) answers -EBADF / -EISDIR / -EINVAL on a handle that is not a readable file):
    [R_c_read1] gives [blocked e = false], so no read stalls and [RK]'s [again = 0] stands; gz_load answers 0 or
    -1; gz_avail has its failed-load branch again (the 1.3.1 one); the COPY arm of gz_fetch after a load that
    failed with bytes read is [unr] in the model (g7), on both sides. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU MRelO MRelW.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The read handle's invariant on the plain side                             *)
(* ------------------------------------------------------------------------- *)

Definition ilen {ptr DS IS} (g : gzst ptr DS IS) : Prop :=
  0 < g_size g -> (Z.to_nat (g_size g) <= length (b_data (g_in g)))%nat.
Definition olen {ptr DS IS} (g : gzst ptr DS IS) : Prop :=
  0 < g_size g -> (2 * Z.to_nat (g_size g) <= length (b_data (g_out g)))%nat.
Definition nodef {ptr DS IS} (g : gzst ptr DS IS) : Prop := forall d, s_z (g_strm g) <> ZDef d.
Definition infsz {ptr DS IS} (g : gzst ptr DS IS) : Prop := forall i, s_z (g_strm g) = ZInf i -> 0 < g_size g.
Definition hsz {ptr DS IS} (g : gzst ptr DS IS) : Prop := g_how g <> LOOK -> 0 < g_size g.

(** The read handle's invariant: [in] and [out] hold their sizes once allocated, next_in points into [in], no
    deflate state, an inflate state and a way of reading ([how] past LOOK) only once allocated; zlib 1.4: and the
    handle is not stalled ([again = 0]). *)
Definition RK {ptr DS IS} (g : gzst ptr DS IS) : Prop :=
  ilen g /\ olen g /\ nodef g /\ in_user g = false /\ infsz g /\ hsz g /\ g_again g = 0.
Arguments RK : simpl never.

Lemma RK_frame : forall {ptr DS IS} (g h : gzst ptr DS IS), RK g -> g_size h = g_size g ->
  s_z (g_strm h) = s_z (g_strm g) -> in_user h = in_user g -> g_how h = g_how g ->
  (length (b_data (g_in g)) <= length (b_data (g_in h)))%nat ->
  (length (b_data (g_out g)) <= length (b_data (g_out h)))%nat -> g_again h = 0 -> RK h.
Proof.
  intros ptr DS IS g h (L & O & D & U & I & W & A) Es Ez Eu Ew El Eo Ea.
  unfold RK, ilen, olen, nodef, infsz, hsz in *.
  rewrite Es, Ez, Eu, Ew.
  split; [intros Hs; specialize (L Hs); lia|]. split; [intros Hs; specialize (O Hs); lia|].
  split; [exact D | split; [exact U | split; [exact I | split; [exact W | exact Ea]]]].
Qed.

Lemma not_reading_false : forall {ptr DS IS} (g : gzst ptr DS IS), not_reading g = false -> g_mode g = GZ_READ.
Proof.
  intros ptr DS IS g E. unfold not_reading in E. apply orb_false_iff in E. destruct E as [E _].
  apply negb_false_iff, Z.eqb_eq in E. exact E.
Qed.

(** zlib 1.4: a handle that passed the read check has no serious error, or is stalled, or still holds output. *)
Lemma not_reading_err : forall {ptr DS IS} (g : gzst ptr DS IS), not_reading g = false ->
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ g_again g <> 0 \/ x_have (g_x g) <> 0.
Proof.
  intros ptr DS IS g E. unfold not_reading, read_blocked in E. apply orb_false_iff in E. destruct E as [_ E].
  apply andb_false_iff in E. destruct E as [E|E]; [apply andb_false_iff in E; destruct E as [E|E]|].
  - left. apply negb_false_iff, orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E; [left|right]; exact E.
  - right. left. apply Z.eqb_neq in E. exact E.
  - right. right. apply Z.eqb_neq in E. exact E.
Qed.

Lemma zlen_app : forall {A} (a b : list A), zlen (a ++ b) = zlen a + zlen b.
Proof. intros A a b. unfold zlen. rewrite length_app. lia. Qed.

Lemma length_lput_in : forall l off bs, (Z.to_nat off + length bs <= length l)%nat -> length (lput l off bs) = length l.
Proof. intros l off bs H. rewrite length_lput. lia. Qed.

Lemma nth_lput_lo : forall l off bs i, (i < Z.to_nat off)%nat -> (Z.to_nat off <= length l)%nat ->
  nth i (lput l off bs) 0 = nth i l 0.
Proof.
  intros l off bs i H1 H2. rewrite nth_lput.
  destruct (Nat.ltb i (Nat.min (Z.to_nat off) (length l))) eqn:E; [reflexivity|]. apply Nat.ltb_ge in E. lia.
Qed.

Lemma nth_lput_mid : forall l off bs i, (Z.to_nat off <= i < Z.to_nat off + length bs)%nat ->
  (Z.to_nat off <= length l)%nat -> nth i (lput l off bs) 0 = nth (i - Z.to_nat off) bs 0.
Proof.
  intros l off bs i H1 H2. rewrite nth_lput. replace (Nat.min (Z.to_nat off) (length l)) with (Z.to_nat off) by lia.
  destruct (Nat.ltb i (Z.to_nat off)) eqn:E1; [apply Nat.ltb_lt in E1; lia|].
  destruct (Nat.ltb i (Z.to_nat off + length bs)) eqn:E2; [reflexivity | apply Nat.ltb_ge in E2; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* Buffer rules of the read side                                             *)
(* ------------------------------------------------------------------------- *)

Section BufsR.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** The same bytes written into [in] at the same offset (gz_avail's memmove, a read's bytes). *)
Lemma RG_inb_lput : forall (g1 : G1) (g2 : G2) o1 o2 bs1 bs2, RG g1 g2 -> o1 = o2 -> bs1 = bs2 ->
  RG (set_inb (lput (b_data (g_in g1)) o1 bs1) g1) (set_inb (lput (b_data (g_in g2)) o2 bs2) g2).
Proof.
  intros g1 g2 o o2 bs bs2 [C Hz Hi Ho W] <- <-. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|]. intros i Hr. left. exact Hr.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption.
    all: intros; match goal with |- (_ <= length (lput ?l ?o ?b))%nat => pose proof (length_lput_ge l o b) end;
      rmp; lia.
Qed.

(** The same bytes written into [out] at the same offset (a load or a copy into [out]). *)
Lemma RG_outb_lput : forall (g1 : G1) (g2 : G2) o1 o2 bs1 bs2, RG g1 g2 -> o1 = o2 -> bs1 = bs2 ->
  RG (set_outb (lput (b_data (g_out g1)) o1 bs1) g1) (set_outb (lput (b_data (g_out g2)) o2 bs2) g2).
Proof.
  intros g1 g2 o o2 bs bs2 [C Hz Hi Ho W] <- <-. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|]. intros i Hr. left. exact Hr.
  - destruct W; constructor; gsimp; assumption.
Qed.

(** gz_avail's end: the pending input moved to the start of [in] (when there was some), the bytes read after it,
    next_in at 0. *)
Lemma RG_avail_fin : forall (g1 : G1) (g2 : G2) (h1 : G1) (h2 : G2) got1 got2,
  RG g1 g2 -> ilen g1 -> in_user g1 = false -> g_mode g1 = GZ_READ -> RG h1 h2 -> g_size h1 = g_size g1 ->
  b_data (g_in h1) = (if s_ain (g_strm g1) =? 0 then b_data (g_in g1) else lput (b_data (g_in g1)) 0 (in_avail g1)) ->
  b_data (g_in h2) = (if s_ain (g_strm g1) =? 0 then b_data (g_in g2) else lput (b_data (g_in g2)) 0 (in_avail g1)) ->
  got1 = got2 -> zlen got1 <= Z.max 0 (g_size g1 - s_ain (g_strm g1)) ->
  RG (set_src (SrcIn 0) (set_ain (s_ain (g_strm g1) + zlen got1)
        (set_inb (lput (b_data (g_in h1)) (s_ain (g_strm g1)) got1) h1)))
     (set_src (SrcIn 0) (set_ain (s_ain (g_strm g1) + zlen got2)
        (set_inb (lput (b_data (g_in h2)) (s_ain (g_strm g1)) got2) h2))).
Proof.
  intros g1 g2 h1 h2 got got2 [C Hz Hi Ho W] HL HU Hmr [C' Hz' Hi' Ho' W'] Es E1 E2 <- Hb.
  unfold in_user in HU. destruct (s_src (g_strm g1)) as [off|bs o] eqn:Es1; [|discriminate].
  pose proof (wf_off _ W off Es1) as Hoff. pose proof (wf_inroom _ W off Es1 Hmr) as Hroom.
  pose proof (wf_ain _ W) as Hain. pose proof (wf_size _ W) as Hsz. pose proof (wf_fresh _ W) as Hfr.
  assert (Hia : in_avail g1 = lsub (b_data (g_in g1)) off (s_ain (g_strm g1)))
    by (unfold in_avail; rewrite Es1; reflexivity).
  destruct Hi as [Hl12 _]. destruct Hi' as [Hl12' _].
  set (a := s_ain (g_strm g1)) in *.
  (* the bytes of the final [in] below a + |got| are the same on both sides *)
  assert (Key : forall i, (i < Z.to_nat (a + zlen got))%nat ->
            nth i (lput (b_data (g_in h1)) a got) 0 = nth i (lput (b_data (g_in h2)) a got) 0).
  { intros i Hi.
    destruct (Z.eq_dec (g_size g1) 0) as [E0|Hpos].
    - destruct (Hfr E0) as [Ein _]. unfold in_end in Ein. rewrite Es1 in Ein. exfalso.
      unfold zlen in *. rewrite E0 in Hb. lia.
    - assert (HL1 : (Z.to_nat (g_size g1) <= length (b_data (g_in g1)))%nat) by (apply HL; lia).
      assert (Hla : length (in_avail g1) = Z.to_nat a).
      { rewrite Hia, length_lsub. lia. }
      assert (HD1 : (Z.to_nat a <= length (b_data (g_in h1)))%nat).
      { rewrite E1. destruct (a =? 0); [lia|]. rewrite length_lput_in; [lia|]. rewrite Hla. lia. }
      assert (HD2 : (Z.to_nat a <= length (b_data (g_in h2)))%nat).
      { rewrite E2. destruct (a =? 0); [lia|]. rewrite length_lput_in; [lia|]. rewrite Hla. lia. }
      destruct (Nat.lt_ge_cases i (Z.to_nat a)) as [Lo|Hi2].
      + rewrite (nth_lput_lo _ _ _ _ Lo HD1), (nth_lput_lo _ _ _ _ Lo HD2), E1, E2.
        destruct (a =? 0) eqn:Ea; [apply Z.eqb_eq in Ea; lia|].
        rewrite !(nth_lput_mid _ 0 _ i); cbn [Z.to_nat]; try lia; reflexivity.
      + unfold zlen in Hi. rewrite (nth_lput_mid _ a got i), (nth_lput_mid _ a got i); try lia; reflexivity. }
  split.
  - destruct C'; constructor; gsimp; try congruence.
  - exact Hz'.
  - gsimp. split; [apply lput_length_eq, Hl12'|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr.
    apply Key. lia.
  - exact Ho'.
  - unfold zlen in *. try change (2 ^ 32) with 4294967296 in *. try change (2 ^ 31) with 2147483648 in *.
    try change (2 ^ 30) with 1073741824 in *.
    destruct W'; constructor; gsimp.
    + exact wf_xnext.
    + intros off' E. inversion E. lia.
    + intros bs' off' E. discriminate.
    + lia.
    + exact wf_size.
    + exact wf_want.
    + exact wf_skip.
    + exact wf_have.
    + exact wf_whave.
    + exact wf_nout.
    + intros off' E. inversion E. subst. lia.
    + intros E. unfold in_end. gsimp. destruct (Hfr ltac:(lia)) as [Ein _]. unfold in_end in Ein. rewrite Es1 in Ein.
      split; [lia | exact (proj2 (wf_fresh E))].
    + exact wf_def.
    + intros Hs'. pose proof (length_lput_ge (b_data (g_in h1)) a got). specialize (wf_inlen Hs'). lia.
    + intros Hm' Hs'. pose proof (length_lput_ge (b_data (g_in h1)) a got). specialize (wf_inlen2 Hm' Hs'). lia.
    + intros off' E. inversion E. subst. lia.
Qed.

(** An inflate state replaced by a related one. *)
Lemma RG_zinf : forall (g1 : G1) (g2 : G2) i1 i2, RG g1 g2 -> RI i1 i2 -> RG (set_z (ZInf i1) g1) (set_z (ZInf i2) g2).
Proof.
  intros g1 g2 i1 i2 [C Hz Hi Ho W] HI. split.
  - destruct C; constructor; gsimp; congruence.
  - exact HI.
  - exact Hi.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption. intros d E. discriminate.
Qed.

(** gz_look's allocation that failed at inflateInit2: the fresh buffers are dropped again ([size = 0]). *)
Lemma RG_look_fail : forall (g1 : G1) (g2 : G2) q1 q2 o1 o2 q1' q2' i1 i2 w1 w2, RG g1 g2 -> g_size g1 = 0 ->
  is_some q1 = is_some q2 -> is_some q1' = is_some q2' -> length o1 = length o2 -> length i1 = length i2 -> w1 = w2 ->
  RG (set_size 0 (set_src (SrcIn 0) (set_ain 0 (set_size w1 (set_out (mkBuf q1 o1) (set_in (mkBuf q1' i1) g1))))))
     (set_size 0 (set_src (SrcIn 0) (set_ain 0 (set_size w2 (set_out (mkBuf q2 o2) (set_in (mkBuf q2' i2) g2)))))).
Proof.
  intros g1 g2 q1 q2 o1 o2 q1' q2' i1 i2 w w2 [C Hz Hi Ho W] Es Eq Eq' Eo Ei <-.
  pose proof (wf_fresh _ W Es) as [Ein En]. pose proof (wf_have _ W) as Hh. rewrite Es in Hh. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - apply agrees_none; [exact Ei|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. lia.
  - apply agrees_none; [exact Eo|]. intros i [Hr|(_ & Hr)]; gsimp_in Hr; lia.
  - destruct W; constructor; gsimp; try assumption; try lia; try (intros; lia).
    + intros off E. inversion E. lia.
    + intros bs off E. discriminate.
    + intros off E. inversion E. lia.
    + intros _. unfold in_end. gsimp. split; [reflexivity | exact En].
    + intros d E. destruct (wf_def d E). lia.
    + intros off E. inversion E. lia.
Qed.

(** gz_look's size, once both buffers are allocated ([in] holds [want] bytes; MRelW's RG_init_dir asks twice that, as
    a writer's [in] does). *)
Lemma RG_init_rd : forall (g1 : G1) (g2 : G2) w1 w2, RG g1 g2 -> g_size g1 = 0 -> w1 = w2 -> 0 < w1 < 2 ^ 30 ->
  g_mode g1 = GZ_READ -> (Z.to_nat w1 <= length (b_data (g_in g1)))%nat ->
  RG (set_size w1 g1) (set_size w2 g2).
Proof.
  intros g1 g2 w w2 [C Hz Hi Ho W] Es <- Hw Hm Hlen.
  pose proof (wf_fresh _ W Es) as [Ein En]. pose proof (wf_have _ W) as Hh.
  pose proof (wf_off _ W) as Hoff. pose proof (wf_ain _ W) as Ha.
  assert (Hsrc : forall off, s_src (g_strm g1) = SrcIn off -> off = 0 /\ s_ain (g_strm g1) = 0).
  { intros off E. unfold in_end in Ein. rewrite E in Ein. specialize (Hoff off E). lia. }
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros off E; destruct (Hsrc off E); lia | intros d E; destruct (wf_def d E); lia
               | intros Hm'; contradiction | intros; lia ].
Qed.

(** avail_out set (no deflate state: [wf_def] reads it only then). *)
Lemma RG_aout : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RK g1 -> RG (set_aout v1 g1) (set_aout v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- (_ & _ & KD & _ & _ & _). split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption. intros d E. exfalso. exact (KD d E).
Qed.

(** gz_fetch's GZIP round: next_out back to the start of [out], avail_out set; the read window is kept. *)
Lemma RG_nout0 : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RK g1 ->
  RG (set_nout 0 (set_aout v1 g1)) (set_nout 0 (set_aout v2 g2)).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- (_ & _ & KD & _ & _ & _). split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; gsimp_in Hr; [lia | right; split; assumption].
  - destruct W; constructor; gsimp; try assumption; try lia.
    + intros E. split; [exact (proj1 (wf_fresh E)) | reflexivity].
    + intros d E. exfalso. exact (KD d E).
Qed.

(** gz_decomp's window: x.have = what inflate wrote, x.next where it started; both inside [0, next_out). *)
Lemma RG_win : forall (g1 : G1) (g2 : G2) a1 a2 h1 h2, RG g1 g2 -> a1 = a2 -> h1 = h2 -> g_mode g1 = GZ_READ ->
  0 <= a1 -> 0 <= h1 -> a1 + h1 <= s_nout (g_strm g1) -> h1 <= 2 * g_size g1 ->
  RG (set_xnext a1 (set_have h1 g1)) (set_xnext a2 (set_have h2 g2)).
Proof.
  intros g1 g2 a a2 h h2 [C Hz Hi Ho W] <- <- Hm Ha Hh Hn Hs. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; left; lia.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn'; contradiction.
Qed.

(** gz_fetch's COPY round: the bytes read land at the start of [out], x.next = 0, x.have = their number. *)
Lemma RG_load_out : forall (g1 : G1) (g2 : G2) bs1 bs2 h1 h2, RG g1 g2 -> bs1 = bs2 -> h1 = zlen bs1 -> h2 = h1 ->
  g_mode g1 = GZ_READ -> zlen bs1 <= 2 * g_size g1 ->
  RG (set_xnext 0 (set_have h1 (set_outb (lput (b_data (g_out g1)) 0 bs1) g1)))
     (set_xnext 0 (set_have h2 (set_outb (lput (b_data (g_out g2)) 0 bs2) g2))).
Proof.
  intros g1 g2 bs bs2 h h2 [C Hz Hi Ho W] <- -> -> Hm Hs. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; left; exact Hr | right; unfold zlen in Hr; cbn [Z.to_nat]; lia].
  - unfold zlen in *. destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn'; contradiction.
Qed.

(** minigzip (S1, 2026-11-12), over S2's g7 Gz/GzRead: gz_fetch's COPY round after a load that FAILED with no byte
    read: nothing lands in [out], x.have = 0, x.next is left as it was (C returns -1 before that store). *)
Lemma RG_load_fail : forall (g1 : G1) (g2 : G2) bs1 bs2 h1 h2, RG g1 g2 -> bs1 = bs2 -> h1 = 0 -> h2 = 0 ->
  RG (set_have h1 (set_outb (lput (b_data (g_out g1)) 0 bs1) g1))
     (set_have h2 (set_outb (lput (b_data (g_out g2)) 0 bs2) g2)).
Proof.
  intros g1 g2 bs bs2 h h2 H <- -> ->. apply RG_have0. apply RG_outb_lput; [exact H | reflexivity | reflexivity].
Qed.

(** The bytes a read takes from the window [x.next, x.next + k) of [out] are the same on both sides. *)
Lemma out_win_lsub : forall (g1 : G1) (g2 : G2) k, RG g1 g2 -> g_mode g1 = GZ_READ -> 0 <= k <= x_have (g_x g1) ->
  lsub (b_data (g_out g1)) (x_next (g_x g1)) k = lsub (b_data (g_out g2)) (x_next (g_x g1)) k.
Proof.
  intros g1 g2 k [C Hz Hi Ho W] Hm Hk. pose proof (wf_xnext _ W) as Hx. apply (agrees_lsub _ _ _ _ _ Ho).
  intros i Hr. right. split; [exact Hm | lia].
Qed.

Lemma win_app : forall (g1 : G1) (g2 : G2) acc k, RG g1 g2 -> g_mode g1 = GZ_READ -> 0 <= k <= x_have (g_x g1) ->
  acc ++ lsub (b_data (g_out g1)) (x_next (g_x g1)) k = acc ++ lsub (b_data (g_out g2)) (x_next (g_x g1)) k.
Proof. intros g1 g2 acc k H Hm Hk. rewrite (out_win_lsub g1 g2 k H Hm Hk). reflexivity. Qed.

(** gz_decomp to the caller's buffer leaves x.have = what it returned and [out] unread there; with x.have back at 0
    the states are related again. *)
Lemma RG_unhave : forall (g1 : G1) (g2 : G2), RG (set_have 0 g1) (set_have 0 g2) -> x_have (g_x g1) = 0 ->
  g_x g1 = g_x g2 -> RG g1 g2.
Proof.
  intros g1 g2 H E Ex.
  assert (E2 : x_have (g_x g2) = 0) by (rewrite <- Ex; exact E).
  assert (I1 : set_have 0 g1 = g1).
  { destruct g1 as [s1 [h1 nx1 p1'] m1 f1 pa1 sz1 w1 i1 o1 d1 j1 ho1 ag1 st1 e1 pt1 l1 sg1 rs1 sk1 se1 er1 ms1 sm1].
    cbn in E. subst h1. reflexivity. }
  assert (I2 : set_have 0 g2 = g2).
  { destruct g2 as [s2 [h2 nx2 p2'] m2 f2 pa2 sz2 w2 i2 o2 d2 j2 ho2 ag2 st2 e2 pt2 l2 sg2 rs2 sk2 se2 er2 ms2 sm2].
    cbn in E2. subst h2. reflexivity. }
  rewrite I1, I2 in H. exact H.
Qed.

(** gz_look's COPY: the pending input copied to the start of [out], x.next = 0, x.have = avail_in. *)
Lemma RG_copy : forall (g1 : G1) (g2 : G2) h1 h2 bs1 bs2, RG g1 g2 -> RK g1 -> 0 < g_size g1 -> g_mode g1 = GZ_READ ->
  bs1 = in_avail g1 -> bs2 = bs1 -> h1 = s_ain (g_strm g1) -> h2 = h1 ->
  RG (set_have h1 (set_outb (lput (b_data (g_out g1)) 0 bs1) (set_xnext 0 g1)))
     (set_have h2 (set_outb (lput (b_data (g_out g2)) 0 bs2) (set_xnext 0 g2))).
Proof.
  intros g1 g2 h h2 bs bs2 [C Hz Hi Ho W] (KL & KO & KD & KU & KI & KH & KA) Hs Hm -> -> -> ->.
  unfold in_user in KU. destruct (s_src (g_strm g1)) as [off|ub o] eqn:Es; [|discriminate].
  pose proof (wf_off _ W off Es) as Hoff. pose proof (wf_inroom _ W off Es Hm) as Hroom.
  pose proof (wf_ain _ W) as Hain. pose proof (KL Hs) as HL.
  assert (Hla : length (in_avail g1) = Z.to_nat (s_ain (g_strm g1))).
  { unfold in_avail. rewrite Es, length_lsub. lia. }
  split.
  - destruct C; constructor; gsimp; try congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr.
    + left. left. exact Hr.
    + right. rewrite Hla. cbn [Z.to_nat]. lia.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn; contradiction.
Qed.

End BufsR.

(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma uint_max_val : UINT_MAX = 4294967295.
Proof. reflexivity. Qed.
Lemma int_max_val : INT_MAX = 2147483647.
Proof. reflexivity. Qed.

(** The order tests as propositions. *)
Ltac rtests2 :=
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ >? _) = true |- _ => apply Z.gtb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  end.

(** zlib 1.4: the compound tests split into their parts, where that makes no case ([||] false, [&&] true, [negb]):
    1.4's loops end on tests like [(len - k =? 0) || negb (err =? Z_OK)]. *)
Ltac rbools :=
  repeat match goal with
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  end.

(** Arithmetic with the appended byte lists split, and the tests inside cased and read as propositions. *)
Ltac rarithR := rbools; rewrite ?zlen_app, ?uint_max_val, ?int_max_val in *;
  repeat match goal with
         | H : true = true -> _ |- _ => specialize (H eq_refl)
         | H : false = false -> _ |- _ => specialize (H eq_refl)
         | H : true = false -> _ |- _ => clear H
         | H : false = true -> _ |- _ => clear H
         end;
  first [ (* no [simpl]: it turns [2 * x] into a match lia cannot read *)
          rgzu_hyps; try (progress autorewrite with gzu); rwf; rbounds; gsimp;
          repeat match goal with H : _ |- _ => progress gsimp_in H end; try rsync; rpow;
          unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
            Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
          repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
          rtests; rtests2; lia
        | rarith ].

(** Before a length or size [lia] late in a long walk: drop the hypotheses lia case-splits on (implications,
    disjunctions, negations).  These goals do not need them, and with dozens of them in the context one [lia] call
    took up to 263 s (R_gz_decomp_loop's finisher, 1043 s in all). *)
Ltac rclear_split :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  end.

(** [lia] on the cleared context first, on the whole context only if that fails. *)
Ltac rlia := first [ (rclear_split; lia) | lia ].

(** A length bound on the byte lists a loop collects. *)
Ltac rlen := unfold zlen in *; rewrite ?length_app, ?length_firstn, ?length_skipn in *; rlia.

(** The read side's rules for [rg]. *)
Ltac rg_R :=
  match goal with
  | |- MRel.RG _ _ (set_have 0 ?a) _ =>
      match goal with H : MRel.RG _ _ (set_have 0 a) _ |- _ => exact H end
  | |- MRel.RG _ _ ?a ?b =>
      match goal with H : MRel.RG _ _ (set_have 0 a) (set_have 0 b) |- _ =>
        eapply RG_unhave; [exact H | first [assumption | congruence] | first [assumption | congruence]] end
  | |- MRel.RG _ _ (set_size 0 (set_src (SrcIn 0) (set_ain 0 (set_size _ (set_out _ (set_in _ _)))))) _ =>
      eapply RG_look_fail
  | |- MRel.RG _ _ (set_size _ (set_out _ (set_in _ _))) _ => eapply RG_init_rd
  | |- MRel.RG _ _ (set_have _ (set_outb (lput _ 0 _) (set_xnext 0 _))) _ => eapply RG_copy
  | |- MRel.RG _ _ (set_xnext 0 (set_have _ (set_outb (lput _ 0 _) _))) _ => eapply RG_load_out
  (* minigzip (S1): the COPY round after a failed load with no byte read (only with that fact at hand) *)
  | |- MRel.RG _ _ (set_have (zlen ?l) (set_outb (lput _ 0 ?l) _)) _ =>
      match goal with H : zlen l = 0 |- _ => eapply RG_load_fail; [ | reflexivity | exact H | exact H ] end
  | |- MRel.RG _ _ (set_xnext (_ - _) (set_have _ _)) _ => eapply RG_win
  | |- MRel.RG _ _ (set_nout 0 (set_aout _ _)) _ => eapply RG_nout0
  | |- MRel.RG _ _ (set_aout _ _) _ => eapply RG_aout
  | |- MRel.RG _ _ (set_z (ZInf _) _) _ => eapply RG_zinf
  | |- MRel.RG _ _ (set_inb (lput _ _ _) _) _ => eapply RG_inb_lput
  | |- MRel.RG _ _ (set_outb (lput _ _ _) _) _ => eapply RG_outb_lput
  end.

(** [RK] of a state: a hypothesis, or by computation from the base state's [RK] (unfolded), its [WF] and the
    fresh buffers' lengths. *)
Ltac rkR :=
  first [ assumption
        | unfold RK, ilen, olen, nodef, infsz, hsz in *; rtests;
          repeat match goal with H : _ /\ _ |- _ => destruct H end;
          unfold strm_eq in *; gsimp;
          do 4 (try match goal with H : g_strm ?a = _ |- context [g_strm ?a] => progress rewrite H end);
          do 6 (try match goal with
                    | H : g_in ?a = _ |- context [g_in ?a] => progress rewrite H
                    | H : g_out ?a = _ |- context [g_out ?a] => progress rewrite H
                    | H : g_size ?a = _ |- context [g_size ?a] => progress rewrite H
                    | H : g_how ?a = _ |- context [g_how ?a] => progress rewrite H
                    end);
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
          [ gsimp; intros ?Hs;
            repeat match goal with H : 0 < _ -> _ |- _ =>
              specialize (H ltac:(first [assumption | (rclear_split; rwf; lia)])) end;
            rwf; rewrite ?length_lput in *; rlen
          | gsimp; intros ?Hs;
            repeat match goal with H : 0 < _ -> _ |- _ =>
              specialize (H ltac:(first [assumption | (rclear_split; rwf; lia)])) end;
            rwf; rewrite ?length_lput in *; rlen
          | gsimp; intros ?d ?Ed; first [ discriminate
                                        | match goal with H : forall _, _ <> ZDef _ |- _ => exact (H _ Ed) end ]
          | first [ assumption
                  | (autorewrite with gzv;
                     first [ reflexivity | assumption
                           | match goal with H : g_strm ?a = _ |- in_user ?a = _ =>
                               rewrite (in_user_strm _ _ H); autorewrite with gzv; first [reflexivity | assumption] end ])
                  | (unfold in_user in *; gsimp;
                     do 4 (try match goal with H : g_strm ?a = _ |- context [g_strm ?a] => progress rewrite H end);
                     gsimp; first [reflexivity | assumption]) ]
          | gsimp; intros ?i ?Ei; first [ match goal with H : forall _, _ = ZInf _ -> _ |- _ => eapply H; eassumption end
                                        | (rwf; rlia)
                                        | match goal with H : forall _, _ = ZInf _ -> _ |- _ =>
                                            pose proof (H _ Ei); rwf; rlia end
                                        | match goal with H : forall _, s_z (g_strm ?x) = ZInf _ -> _,
                                                          E : s_z (g_strm ?x) = ZInf _ |- _ =>
                                            pose proof (H _ E); rwf; rlia end
                                        | exfalso; match goal with H : forall _, _ = ZInf _ -> _ |- _ =>
                                            specialize (H _ Ei); rwf; rlia end ]
          | gsimp; intros ?Hn; first [ (exfalso; apply Hn; reflexivity)
                                     | match goal with H : g_how _ <> LOOK -> _ |- _ =>
                                         pose proof (H ltac:(first [exact Hn | (intros ?; apply Hn; congruence)]));
                                         rwf; rlia end
                                     | (rwf; rlia) ]
          | (* zlib 1.4: not stalled; by computation, a hypothesis, or gz_error's / gz_load's frame *)
            gsimp; first [ reflexivity | assumption | congruence
                         | (repeat match goal with H : context [g_again (_ _)] |- _ => progress gsimp_in H end;
                            congruence) ] ] ].

(** [0 < size] of a state holding an inflate state. *)
Ltac rsize :=
  match goal with |- 0 < g_size _ =>
    gsimp; match goal with K : RK ?x, E : s_z (g_strm ?x) = ZInf _ |- 0 < g_size ?x =>
             exact (proj1 (proj2 (proj2 (proj2 (proj2 K)))) _ E) end
  end.

(* rg_step before rg_W: rg_W's catch-all [set_xnext] rule is the write side's (it needs the mode not READ). *)
Ltac rgR := try rsync; repeat (first [rg_R | rg_step | rg_W]);
  first [eassumption | req | rarithR | rzlib | (rtests; rarithR) | rsize | rkR | (intros ?; discriminate)].

(* zlib 1.4: inflate runs in the monad; its rule is [W_inflate] below, applied by GzM/MRelRDt's and MRelRDf's
   [rinfl14] (1.3.1's [rinfl] cased the pure call). *)

Ltac rsideR :=
  first [ rgR
        | let H := rh_of in rewrite ?(rh_strerror _ _ _ _ _ H), ?(rh_vsnprintf _ _ _ _ _ H); reflexivity
        | rarithR
        | assumption
        | (intros ?E; first [discriminate | rarithR | (gsimp; rtests; rarithR) | assumption]) ].

(** The bytes a read collects: the same on both sides (the window of [out] agrees). *)
Ltac rwinR :=
  try rsync;
  first [ reflexivity
        | (eapply win_app; [ first [eassumption | (idtac "WIN P1"; fail)]
                           | first [assumption | congruence | (idtac "WIN P2"; fail)]
                           | first [rarithR | (idtac "WIN P3"; fail)] ]) ].

Ltac rcR0 :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rsideR | eapply (W_fresh H); rsideR | eapply (W_write H); rsideR
        | eapply (W_lseek H); rsideR | eapply (W_close H); rsideR
        | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_read H); rsideR | eapply (R_c_lseek H); rsideR | eapply (R_c_close H); rsideR
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideR | rsideR | rsideR | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideR ].

(** [efr] goals: split, each part from the hypotheses or by computation. *)
Ltac refr := unfold efr, strm_eq in *; gsimp;
  repeat split; try reflexivity; try assumption; try (left; reflexivity); try (left; assumption);
  try (right; assumption); try congruence.

Ltac rfinR := rtests; rmp;
  try (match goal with |- context [efr _ _] => unfold efr, strm_eq end);
  rfin_with ltac:(idtac; rgR).

(** The plain finisher: unfold the result relation and the frames, split, close each part. *)
Ltac rfinL := rtests; rmp; unfold Rprod, Rgz, efr, strm_eq in *; cbn [fst snd] in *;
  repeat match goal with |- _ /\ _ => split end;
  first [reflexivity | assumption | (left; reflexivity) | rgR | rlen].

(** Debugging: print a left goal's hypotheses and fail. *)
Ltac rdbg := match goal with |- ?G => idtac "GOAL" G end;
  try (match goal with H : ?T |- _ => idtac "HYP" H ":" T; fail end); fail 0 "REMAINING".

(** zlib 1.4: a fact about a handle with no serious error (gz_look's result: it has its buffers). *)
Ltac rnrR :=
  match goal with |- (g_err _ = Z_OK \/ g_err _ = Z_BUF_ERROR) -> _ =>
    let E := fresh "E" in intros E;
    first [ rarithR | (destruct E as [E|E]; rarithR) | rsize ]
  end.

(** zlib 1.4: a branch the hypotheses rule out (a failed read: [False] from [R_c_read1]). *)
Ltac rdeadR := match goal with H : False |- _ => destruct H end.

(** The end of a read-side walk: the result relation split, [RK] parts by [rkR]. *)
Ltac rfinK := rtests; rmp; cbv beta; cbn [fst snd];
  repeat match goal with |- _ /\ _ => split end;
  first [ rnrR | rkR | rfinR | rfinL ].

(* ------------------------------------------------------------------------- *)
(* gz_load, gz_avail                                                         *)
(* ------------------------------------------------------------------------- *)

Section Read.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Variable gfuel : nat.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** zlib 1.4, minigzip (S1, 2026-11-12): read(fd, n) through musl's wrapper: the same count and bytes on both
    sides, or the same errno, which is never EAGAIN (GzM/MRel's [Rsysr]): no read stalls, so [again] stays 0.
    (The donor edition,             's B2 for gzio, had "never an errno" here: [inr _ => False].) *)
Lemma R_c_read1 : forall fd1 fd2 n1 n2, fd1 = fd2 -> n1 = n2 ->
  RM (fun r1 r2 => Rcr n1 r1 r2 /\ match r1 with inl _ => True | inr e => blocked e = false end)
     (c_read ops1 fd1 n1) (c_read ops2 fd2 n2).
Proof.
  intros fd fd2 n n2 <- <-. unfold c_read. rbind (Rsysr n); [apply (rh_read _ _ _ _ _ RH)|].
  destruct a as [r bs]. destruct H as (E & V & NA & B). subst. cbn [fst snd] in *.
  rret. cbv beta. split.
  - split; [reflexivity|]. destruct (sys_failed r) eqn:Ef; [exact I|].
    pose proof (sys_failed_ok r V Ef) as P. destruct (B P). lia.
  - destruct (sys_failed r) eqn:Ef; [|exact I]. unfold blocked. apply Z.eqb_neq. lia.
Qed.

(** inflate(strm, Z_NO_FLUSH) in the monad (zlib 1.4), with each side's arguments: GzM/MRel's rh_i_inflate with
    its results as projections (the walker's [rhyp] reads those). *)
Lemma W_inflate : forall i1 i2 b1 b2 ao1 ao2, RI i1 i2 -> b1 = b2 -> ao1 = ao2 ->
  RM (fun r1 r2 => RI (fst (fst (fst (fst r1)))) (fst (fst (fst (fst r2))))
                   /\ snd (fst (fst (fst r1))) = snd (fst (fst (fst r2)))
                   /\ snd (fst (fst r1)) = snd (fst (fst r2)) /\ snd (fst r1) = snd (fst r2) /\ snd r1 = snd r2
                   /\ 0 <= snd (fst (fst (fst r1))) <= zlen b1 /\ zlen (snd (fst (fst r1))) <= Z.max 0 ao1)
     (gi_inflate ops1 i1 b1 ao1) (gi_inflate ops2 i2 b2 ao2).
Proof. intros i1 i2 b1 b2 ao1 ao2 HI <- <-. exact (rh_i_inflate _ _ _ _ _ RH i1 i2 b1 ao1 HI). Qed.

(** GzM/MRelO's [R_gz_error] with more frame facts: the way of reading ([how]) is kept, and (zlib 1.4) [again]. *)
Lemma R_gz_error_k : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_how g1' = g_how g1
                     /\ (g_err g1' = err1 \/ g_err g1' = Z_MEM_ERROR) /\ (err1 <> Z_OK -> g_err g1' <> Z_OK)
                     /\ g_again g1' = g_again g1)
     (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <-. unfold gz_error.
  rbind (fun h1 h2 => RG h1 h2 /\ efr g1 h1 /\ efr g2 h2 /\ g_err h1 = g_err g1 /\ g_how h1 = g_how g1
                      /\ g_again h1 = g_again g1).
  - pose proof (rc_msg _ _ (rg_c _ _ _ _ H)) as Em.
    destruct (g_msg g1) as [[q1 m1]|] eqn:E1, (g_msg g2) as [[q2 m2]|] eqn:E2; cbn in Em; try discriminate.
    + rbind (fun (_ : unit) (_ : unit) => True).
      * rewrite <- (rc_err _ _ (rg_c _ _ _ _ H)). destruct (negb (g_err g1 =? Z_MEM_ERROR)).
        -- apply (rh_free _ _ _ _ _ RH).
        -- rret. exact I.
      * rret. split; [apply RG_msg; [exact H | reflexivity]|]. unfold efr, strm_eq. gsimp. intuition.
    + rret. split; [exact H|]. unfold efr, strm_eq. intuition.
  - destruct H0 as (H1 & F1 & F2 & _ & Hw & Hg). cbv zeta.
    (* zlib 1.4: gz_error sets the error on the state as it is (x.have is kept) *)
    rename a into h1. rename b into h2.
    assert (F3 : forall e (z : option (p1 * list Z)) (z' : option (p2 * list Z)),
               efr g1 (set_msg z (set_err e h1)) /\ efr g2 (set_msg z' (set_err e h2))).
    { intros. unfold efr, strm_eq in *. gsimp. intuition. }
    assert (F4 : forall (x : G1), (g_err x = err \/ g_err x = Z_MEM_ERROR) -> err <> Z_OK -> g_err x <> Z_OK).
    { intros x [->| ->] Hn; [exact Hn | unfold Z_MEM_ERROR, Z_OK; lia]. }
    destruct msg as [m|].
    + destruct (err =? Z_MEM_ERROR).
      * rret. split; [rg|].
        refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ (conj _ _))))).
        -- gsimp. exact Hw.
        -- left. reflexivity.
        -- apply F4. left. reflexivity.
        -- gsimp. exact Hg.
      * gsimp. rewrite <- (rc_path _ _ (rg_c _ _ _ _ H1)).
        rbind (@Rsome p1 p2); [apply (rh_malloc _ _ _ _ _ RH)|]. rhyp.
        -- rret. split; [apply RG_msg; [rg | reflexivity]|].
           refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ (conj _ _))))).
           ++ gsimp. exact Hw.
           ++ left. reflexivity.
           ++ apply F4. left. reflexivity.
           ++ gsimp. exact Hg.
        -- rret. split; [rg|].
           refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ (conj _ _))))).
           ++ gsimp. exact Hw.
           ++ right. reflexivity.
           ++ apply F4. right. reflexivity.
           ++ gsimp. exact Hg.
    + rret. split; [rg|].
      refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ (conj _ _))))).
      * gsimp. exact Hw.
      * left. reflexivity.
      * apply F4. left. reflexivity.
      * gsimp. exact Hg.
Qed.

Lemma R_gz_error_kne : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  err1 <> Z_OK ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_how g1' = g_how g1
                     /\ (g_err g1' = err1 \/ g_err g1' = Z_MEM_ERROR) /\ g_err g1' <> Z_OK
                     /\ g_again g1' = g_again g1)
     (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H Ee Em Hn. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error_k; assumption|].
  intros a b (Hab & F1 & F2 & Fw & Fe & F3 & Fg).
  exact (conj Hab (conj F1 (conj F2 (conj Fw (conj Fe (conj (F3 Hn) Fg)))))).
Qed.

Lemma R_gz_error_kf : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_how g1' = g_how g1
                     /\ (g_err g1' = err1 \/ g_err g1' = Z_MEM_ERROR) /\ g_again g1' = g_again g1)
     (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H Ee Em. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error_k; assumption|].
  intros a b (Hab & F1 & F2 & Fw & Fe & _ & Fg). exact (conj Hab (conj F1 (conj F2 (conj Fw (conj Fe Fg))))).
Qed.

(** gz_error's frame with the seek request kept too (gz_reset's [seek = 0] reaches gzopen's handle). *)
Lemma R_gz_error_ks : forall (g1 : G1) (g2 : G2) err msg, RG g1 g2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_how g1' = g_how g1 /\ g_seek g1' = g_seek g1
                     /\ g_again g1' = g_again g1)
     (gz_error ops1 g1 err msg) (gz_error ops2 g2 err msg).
Proof.
  intros g1 g2 err msg H. unfold gz_error.
  rbind (fun h1 h2 => RG h1 h2 /\ efr g1 h1 /\ efr g2 h2 /\ g_how h1 = g_how g1 /\ g_seek h1 = g_seek g1
                      /\ g_again h1 = g_again g1).
  - pose proof (rc_msg _ _ (rg_c _ _ _ _ H)) as Em.
    destruct (g_msg g1) as [[q1 m1]|] eqn:E1, (g_msg g2) as [[q2 m2]|] eqn:E2; cbn in Em; try discriminate.
    + rbind (fun (_ : unit) (_ : unit) => True).
      * rewrite <- (rc_err _ _ (rg_c _ _ _ _ H)). destruct (negb (g_err g1 =? Z_MEM_ERROR)).
        -- apply (rh_free _ _ _ _ _ RH).
        -- rret. exact I.
      * rret. split; [apply RG_msg; [exact H | reflexivity]|]. unfold efr, strm_eq. gsimp. intuition.
    + rret. split; [exact H|]. unfold efr, strm_eq. intuition.
  - destruct H0 as (H1 & F1 & F2 & Hw & Hs & Hg). cbv zeta.
    (* zlib 1.4: gz_error sets the error on the state as it is (x.have is kept) *)
    rename a into h1. rename b into h2.
    assert (F3 : forall e (z : option (p1 * list Z)) (z' : option (p2 * list Z)),
               efr g1 (set_msg z (set_err e h1)) /\ efr g2 (set_msg z' (set_err e h2))).
    { intros. unfold efr, strm_eq in *. gsimp. intuition. }
    destruct msg as [m|].
    + destruct (err =? Z_MEM_ERROR).
      * rret. split; [rg|].
        refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ _)))); gsimp; assumption.
      * gsimp. rewrite <- (rc_path _ _ (rg_c _ _ _ _ H1)).
        rbind (@Rsome p1 p2); [apply (rh_malloc _ _ _ _ _ RH)|]. rhyp.
        -- rret. split; [apply RG_msg; [rg | reflexivity]|].
           refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ _)))); gsimp; assumption.
        -- rret. split; [rg|].
           refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ _)))); gsimp; assumption.
    + rret. split; [rg|].
      refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) (conj _ (conj _ _)))); gsimp; assumption.
Qed.

(** The calls with gz_error's frame (how and again kept) first; the read that does not fail before GzM/MRelO's. *)
Local Ltac rcRk :=
  first [ eapply R_c_read1; rsideR
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply R_gz_error_kne; [rsideR | rsideR | rsideR | exact Hn]
          end
        | eapply R_gz_error_kf; rsideR
        | rcR0 ].

(** The load loop: the bytes read, no more than asked; the handle as it was but for [eof], or as gz_error leaves
    it after a failed read (zlib 1.4, minigzip: the answer is 0 or -1; no read answers EAGAIN, so [again] is
    kept).  The failed read's branch is walked by hand: [blocked e] is rewritten to [false] first. *)
Lemma R_gz_load_loop : forall n (g1 : G1) (g2 : G2) len acc, RG g1 g2 -> zlen acc <= Z.max 0 len ->
  RM (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ efr g1 (fst (fst r1)) /\ efr g2 (fst (fst r2))
                   /\ zlen (snd (fst r1)) <= Z.max 0 len /\ g_how (fst (fst r1)) = g_how g1
                   /\ -1 <= snd r1 <= 0 /\ g_again (fst (fst r1)) = g_again g1)
     (gz_load_loop ops1 n g1 len acc) (gz_load_loop ops2 n g2 len acc).
Proof.
  induction n as [|n IH]; intros g1 g2 len acc H Ha; cbn [gz_load_loop].
  - runr.
  - eapply (rh_bind _ _ _ _ _ RH); [eapply R_c_read1; rsideR|].
    intros r1 r2 [[Er Hc] Hb]. subst r2. destruct r1 as [[k bs]|e].
    + rwalk ltac:(first [rcRk | eapply IH; rsideR]) nrm0.
      all: try rfinR.
      all: try rfinL.
      all: rdbg.
    + cbv beta iota zeta. rewrite !Hb. cbn [andb].
      rwalk rcRk nrm0.
      all: try rfinR.
      all: try rfinL.
      all: rdbg.
Qed.

(** gz_load: 1.4 clears [again] first; no read answers EAGAIN, so it answers 0 or -1 and [again] stays 0. *)
Lemma R_gz_load : forall (g1 : G1) (g2 : G2) len, RG g1 g2 ->
  RM (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ efr g1 (fst (fst r1)) /\ efr g2 (fst (fst r2))
                   /\ zlen (snd (fst r1)) <= Z.max 0 len /\ g_how (fst (fst r1)) = g_how g1
                   /\ -1 <= snd r1 <= 0 /\ g_again (fst (fst r1)) = 0)
     (gz_load ops1 gfuel g1 len) (gz_load ops2 gfuel g2 len).
Proof.
  intros g1 g2 len H. unfold gz_load.
  eapply (rh_mono _ _ _ _ _ RH);
    [apply R_gz_load_loop; [apply RG_again; [exact H | reflexivity] | unfold zlen; cbn; lia]|].
  intros a b (HP & F1 & F2 & Hb & Hw & Hr & Hg).
  exact (conj HP (conj F1 (conj F2 (conj Hb (conj Hw (conj Hr Hg)))))).
Qed.

(** What gz_avail leaves alone ([out], next_out / avail_out, the zlib state, x, how; x.have may drop to 0). *)
Local Notation AFR g h := (g_out h = g_out g /\ s_nout (g_strm h) = s_nout (g_strm g)
  /\ s_aout (g_strm h) = s_aout (g_strm g) /\ s_z (g_strm h) = s_z (g_strm g) /\ x_next (g_x h) = x_next (g_x g)
  /\ x_pos (g_x h) = x_pos (g_x g) /\ (x_have (g_x h) = x_have (g_x g) \/ x_have (g_x h) = 0)
  /\ g_how h = g_how g).

(** gz_avail: the pending input moved to the start of [in], then filled from the file.  (zlib 1.4: on a READ
    handle; GzM/MRel's wf_inroom bounds the pending input by [size] only there.) *)
Lemma R_gz_avail : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ g_size (fst r1) = g_size g1
                   /\ AFR g1 (fst r1))
     (gz_avail ops1 gfuel g1) (gz_avail ops2 gfuel g2).
Proof.
  intros g1 g2 H K Hmr. pose proof K as (KL & KO & KD & KU & KI & KH & KA). unfold gz_avail.
  rewrite <- (rc_err _ _ (rg_c _ _ _ _ H)), <- (rc_eof _ _ (rg_c _ _ _ _ H)).
  destruct (negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))).
  { rret. cbv beta. cbn [fst snd]. split; [split; [exact H | reflexivity]|].
    repeat match goal with |- _ /\ _ => split end; first [exact K | reflexivity | left; reflexivity]. }
  destruct (negb (g_eof g1 =? 0)).
  { rret. cbv beta. cbn [fst snd]. split; [split; [exact H | reflexivity]|].
    repeat match goal with |- _ /\ _ => split end; first [exact K | reflexivity | left; reflexivity]. }
  cbv zeta. rewrite <- (rc_ain _ _ (rg_c _ _ _ _ H)), (in_avail_rg _ _ _ _ H).
  set (a := s_ain (g_strm g1)).
  set (k1 := if negb (a =? 0) then set_inb (lput (b_data (g_in g1)) 0 (in_avail g1)) g1 else g1).
  set (k2 := if negb (a =? 0) then set_inb (lput (b_data (g_in g2)) 0 (in_avail g1)) g2 else g2).
  assert (Hk : RG k1 k2) by (unfold k1, k2; destruct (negb (a =? 0)); [apply RG_inb_lput; auto | exact H]).
  assert (Ek1 : b_data (g_in k1) = (if a =? 0 then b_data (g_in g1) else lput (b_data (g_in g1)) 0 (in_avail g1)))
    by (unfold k1; destruct (a =? 0); reflexivity).
  assert (Ek2 : b_data (g_in k2) = (if a =? 0 then b_data (g_in g2) else lput (b_data (g_in g2)) 0 (in_avail g1)))
    by (unfold k2; destruct (a =? 0); reflexivity).
  assert (Sk1 : g_strm k1 = g_strm g1 /\ g_size k1 = g_size g1 /\ g_mode k1 = g_mode g1 /\ g_out k1 = g_out g1
                /\ g_x k1 = g_x g1 /\ g_how k1 = g_how g1
                /\ (length (b_data (g_in g1)) <= length (b_data (g_in k1)))%nat).
  { unfold k1. destruct (negb (a =? 0)); gsimp;
      (split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |
        split; [reflexivity | split; [reflexivity | ]]]]]]); [apply length_lput_ge | lia]. }
  replace (g_size k2) with (g_size k1) by (unfold k1, k2; destruct (negb (a =? 0)); gsimp; apply (rc_size _ _ (rg_c _ _ _ _ H))).
  apply (rh_bind _ _ _ _ _ RH _ _ _ _ (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ efr k1 (fst (fst r1))
                      /\ efr k2 (fst (fst r2)) /\ zlen (snd (fst r1)) <= Z.max 0 (g_size k1 - a)
                      /\ g_how (fst (fst r1)) = g_how k1 /\ -1 <= snd r1 <= 0 /\ g_again (fst (fst r1)) = 0)).
  { apply R_gz_load. exact Hk. }
  intros [[h1 got1] r1] [[h2 got2] r2] HR. cbv beta iota.
  destruct HR as (HP & F1 & F2 & Hb & Hw1 & Hr0 & Hag). unfold Rprod in HP. cbn [fst snd] in *.
  destruct HP as [[Hh Eg] Er].
  subst got2 r2.
  destruct Sk1 as (Ss & Sz & Sm & So & Sx & Sw & Sl).
  destruct F1 as (Ei1 & Eo1 & Es1 & Ex1 & Ep1 & Ez1 & Em1 & Eh1 & _).
  destruct F2 as (Ei2 & _ & Es2 & _ & _ & Ez2 & Em2 & _).
  unfold strm_eq in Es1, Es2.
  assert (Fh : AFR g1 h1).
  { rewrite Eo1, Es1, Ss, So, Hw1, Sw. rewrite Sx in Ex1, Ep1, Eh1.
    refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Ex1 (conj Ep1 (conj Eh1 eq_refl))))))). }
  assert (Kh : RK h1).
  { apply (RK_frame g1 h1 K); [congruence | rewrite Es1, Ss; reflexivity | rewrite (in_user_strm _ _ Es1);
      apply in_user_strm, Ss | congruence | rewrite Ei1; exact Sl | rewrite Eo1, So; lia | exact Hag]. }
  destruct Kh as (KL' & KO' & KD' & KU' & KI' & KH' & KA').
  (* minigzip (S1, 2026-11-12): a failed load (a read's errno): the bytes read before it are in [in], avail_in
     is not updated (the 1.3.1 branch, with [again] kept at 0) *)
  destruct (r1 =? -1) eqn:Er1.
  { rret. cbv beta. cbn [fst snd]. split; [split; [apply RG_inb_lput; auto | reflexivity]|].
    split; [| gsimp; split; [congruence | split; [congruence | exact Fh]]].
    unfold RK, ilen, olen, nodef, infsz, hsz in *. gsimp.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + intros Hs. specialize (KL' Hs). pose proof (length_lput_ge (b_data (g_in h1)) a got1). lia.
    + exact KO'.
    + exact KD'.
    + exact KU'.
    + exact KI'.
    + exact KH'.
    + exact KA'. }
  rret. cbv beta. cbn [fst snd]. split; [split|].
  - replace (g_size k1) with (g_size g1) in Hb by (symmetry; exact Sz).
    exact (RG_avail_fin RD RI g1 g2 h1 h2 got1 got1 H KL KU Hmr Hh ltac:(congruence)
             ltac:(rewrite Ei1; exact Ek1) ltac:(rewrite Ei2; exact Ek2) eq_refl Hb).
  - reflexivity.
  - split; [| gsimp; split; [congruence | split; [congruence | exact Fh]]].
    unfold RK, ilen, olen, nodef, infsz, hsz in *. gsimp.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + intros Hs. specialize (KL' Hs). pose proof (length_lput_ge (b_data (g_in h1)) a got1). lia.
    + exact KO'.
    + exact KD'.
    + reflexivity.
    + exact KI'.
    + exact KH'.
    + exact KA'.
Qed.

Lemma W_fresh_len : forall q1 q2 n1 n2, n1 = n2 ->
  RM (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n1) (gfresh ops1 q1 n1) (gfresh ops2 q2 n2).
Proof. intros q1 q2 n1 n2 E. exact (W_fresh RH q1 q2 n1 n2 E). Qed.

(** The calls so far, with their side goals. *)
Local Ltac rcR1 :=
  first [ eapply W_fresh_len; rsideR | rcRk | eapply R_gz_avail; [rsideR | rkR | rsideR] ].

(** gz_look (zlib 1.4): allocate on first use (inflateInit2 for gzip); then GZIP at once (transparent reading off,
    or a later member), or get the first four bytes and go to GZIP or COPY.  A result with no serious error has its
    buffers (1.3.1 said this of a result that passes the read check; 1.4's read check also passes a stalled
    handle). *)
Lemma R_gz_look : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1
                   /\ ((g_err (fst r1) = Z_OK \/ g_err (fst r1) = Z_BUF_ERROR) -> 0 < g_size (fst r1))
                   /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_look ops1 gfuel g1) (gz_look ops2 gfuel g2).
Proof.
  intros g1 g2 H K Hm. unfold gz_look.
  rwalk rcR1 nrm0.
  all: try rfinK.
  all: rdone.
Qed.

End Read.
