(** * GzM.MRel — two runs of the gz layer over two instances are related (lps-gzio-model, 2026-10-21; E0's
      SIM_CALL_SOUND, generic half)

    GzEq/GzRef's reference is the SAME generic program ([MHarnessP.fuzz_one_p]) as the plain model, over another
    instance of [gz_ops] / [h_ops].  So SIM_CALL_SOUND relates two instances of one program: the binary form of
    GzM/MPres.  For a monadic relation [RM] that [gret] / [gbind] / [gunr] keep and that every pair of effects
    meets, the two runs of a gz function relate, from related arguments to related results.

    The value relation [RG] on the gz state:
    - [RGc]: every integer field equal, the path's and message's bytes equal, the buffers' and message's
      pointers both NULL or both not (nothing the layer computes reads a pointer otherwise);
    - [Rz]: the zlib states through [RD] (deflate, E0's DJUNK) and [RI] (inflate, E1's);
    - [BUF]: the buffers' bytes equal where the layer reads what it wrote: [in] below next_in + avail_in,
      [out] below next_out, and (reading) at [x.next, x.next + x.have).  The plain buffers start as fresh junk,
      the reference's as zeros, so nothing more can be asked;
    - [WF]: what keeps the reads inside those ranges, on the plain state.
    The agreement is pointwise ([agrees]): two lists of one length that agree at the positions [P] holds of.
    Past the end both read 0, so identical writes keep it with no bound on where they land ([agrees_lput]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzWrite.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Pointwise agreement of byte lists                                         *)
(* ------------------------------------------------------------------------- *)

Definition agrees (P : nat -> Prop) (l1 l2 : list Z) : Prop :=
  length l1 = length l2 /\ forall i, P i -> nth i l1 0 = nth i l2 0.

Lemma agrees_mono : forall (P Q : nat -> Prop) l1 l2,
  agrees P l1 l2 -> (forall i, Q i -> P i) -> agrees Q l1 l2.
Proof. intros P Q l1 l2 [HL HA] HQ. split; [exact HL|]. intros i Hi. apply HA, HQ, Hi. Qed.

Lemma agrees_none : forall (P : nat -> Prop) l1 l2, length l1 = length l2 -> (forall i, ~ P i) -> agrees P l1 l2.
Proof. intros P l1 l2 HL HP. split; [exact HL|]. intros i Hi. exfalso. exact (HP i Hi). Qed.

Lemma nth_firstn_z : forall (l : list Z) n i, nth i (firstn n l) 0 = if Nat.ltb i n then nth i l 0 else 0.
Proof.
  induction l as [|a l IH]; intros n i.
  - rewrite firstn_nil. destruct (Nat.ltb i n); destruct i; reflexivity.
  - destruct n as [|n]; [cbn; destruct i; reflexivity|].
    destruct i as [|i]; [reflexivity|].
    cbn [firstn nth]. rewrite IH. change (Nat.ltb (S i) (S n)) with (Nat.ltb i n). reflexivity.
Qed.

Lemma nth_skipn_z : forall (l : list Z) n i, nth i (skipn n l) 0 = nth (n + i) l 0.
Proof.
  induction l as [|a l IH]; intros [|n] i; cbn; try reflexivity.
  - destruct i; reflexivity.
  - apply IH.
Qed.

Lemma nth_app_z : forall (l1 l2 : list Z) i,
  nth i (l1 ++ l2) 0 = if Nat.ltb i (length l1) then nth i l1 0 else nth (i - length l1) l2 0.
Proof.
  intros l1 l2 i. destruct (Nat.ltb i (length l1)) eqn:E.
  - apply Nat.ltb_lt in E. apply app_nth1, E.
  - apply Nat.ltb_ge in E. apply app_nth2, E.
Qed.

Lemma nth_over_z : forall (l : list Z) i, (length l <= i)%nat -> nth i l 0 = 0.
Proof. intros l i H. apply nth_overflow, H. Qed.

Lemma length_lput : forall l off bs,
  length (lput l off bs) = (Nat.min (Z.to_nat off) (length l) + length bs + (length l - (Z.to_nat off + length bs)))%nat.
Proof. intros l off bs. unfold lput. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma lput_length_eq : forall l1 l2 off bs, length l1 = length l2 -> length (lput l1 off bs) = length (lput l2 off bs).
Proof. intros l1 l2 off bs H. rewrite !length_lput, H. reflexivity. Qed.

(** What [lput] leaves at position [i]: [l]'s byte before the write, the written byte inside it, [l]'s byte after
    it (past the end of [l] both read 0). *)
Lemma nth_lput : forall l off bs i,
  let m := Nat.min (Z.to_nat off) (length l) in
  nth i (lput l off bs) 0 =
  if Nat.ltb i m then nth i l 0 else if Nat.ltb i (m + length bs) then nth (i - m) bs 0 else nth i l 0.
Proof.
  intros l off bs i m. unfold lput. rewrite nth_app_z, length_firstn. fold m.
  destruct (Nat.ltb i m) eqn:E1.
  - rewrite nth_firstn_z. apply Nat.ltb_lt in E1.
    destruct (Nat.ltb i (Z.to_nat off)) eqn:E2; [reflexivity|]. apply Nat.ltb_ge in E2. lia.
  - apply Nat.ltb_ge in E1. rewrite nth_app_z.
    destruct (Nat.ltb (i - m) (length bs)) eqn:E2, (Nat.ltb i (m + length bs)) eqn:E3;
      apply Nat.ltb_lt in E2 || apply Nat.ltb_ge in E2; apply Nat.ltb_lt in E3 || apply Nat.ltb_ge in E3;
      try reflexivity; try lia.
    rewrite nth_skipn_z.
    destruct (Nat.le_gt_cases (Z.to_nat off) (length l)) as [Hle|Hgt].
    + f_equal. lia.
    + rewrite !nth_over_z by lia. reflexivity.
Qed.

(** Identical writes keep the agreement and add the written positions. *)
Lemma agrees_lput : forall (P : nat -> Prop) l1 l2 off bs,
  agrees P l1 l2 ->
  agrees (fun i => P i \/ (Z.to_nat off <= i < Z.to_nat off + length bs)%nat) (lput l1 off bs) (lput l2 off bs).
Proof.
  intros P l1 l2 off bs [HL HA]. split; [apply lput_length_eq, HL|].
  intros i Hi. rewrite !nth_lput, <- HL.
  set (m := Nat.min (Z.to_nat off) (length l1)).
  destruct (Nat.ltb i m) eqn:E1; [| destruct (Nat.ltb i (m + length bs)) eqn:E2; [reflexivity|]].
  - apply Nat.ltb_lt in E1. destruct Hi as [Hi|Hi]; [apply HA, Hi|]. unfold m in E1. lia.
  - apply Nat.ltb_ge in E1. apply Nat.ltb_ge in E2. destruct Hi as [Hi|Hi]; [apply HA, Hi|].
    destruct (Nat.le_gt_cases (Z.to_nat off) (length l1)) as [Hle|Hgt]; [unfold m in E2; lia|].
    rewrite !nth_over_z by (unfold m in E2; lia). reflexivity.
Qed.

Lemma length_lsub : forall l off n, length (lsub l off n) = Nat.min (Z.to_nat n) (length l - Z.to_nat off).
Proof. intros l off n. unfold lsub. rewrite length_firstn, length_skipn. reflexivity. Qed.

Lemma nth_lsub : forall l off n i, nth i (lsub l off n) 0 = if Nat.ltb i (Z.to_nat n) then nth (Z.to_nat off + i) l 0 else 0.
Proof. intros l off n i. unfold lsub. rewrite nth_firstn_z, nth_skipn_z. reflexivity. Qed.

(** A read of positions that agree reads the same bytes. *)
Lemma agrees_lsub : forall (P : nat -> Prop) l1 l2 off n,
  agrees P l1 l2 -> (forall i, (Z.to_nat off <= i < Z.to_nat off + Z.to_nat n)%nat -> P i) ->
  lsub l1 off n = lsub l2 off n.
Proof.
  intros P l1 l2 off n [HL HA] HP. apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_lsub, HL. reflexivity.
  - intros i Hi. rewrite length_lsub in Hi. rewrite !nth_lsub.
    destruct (Nat.ltb i (Z.to_nat n)) eqn:E; [| reflexivity]. apply Nat.ltb_lt in E. apply HA, HP. lia.
Qed.

Lemma agrees_lget : forall (P : nat -> Prop) l1 l2 off, agrees P l1 l2 -> P (Z.to_nat off) -> lget l1 off = lget l2 off.
Proof. intros P l1 l2 off [_ HA] HP. unfold lget. apply HA, HP. Qed.

(** Fresh buffers of one length agree nowhere in particular. *)

(* ------------------------------------------------------------------------- *)
(* The value relation on the gz state                                        *)
(* ------------------------------------------------------------------------- *)

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Section Value.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).

(** The control part: everything but the pointers, the zlib states and the buffers' bytes. *)
Record RGc (g1 : G1) (g2 : G2) : Prop := mkRGc {
  rc_x : g_x g1 = g_x g2;
  rc_mode : g_mode g1 = g_mode g2;
  rc_fd : g_fd g1 = g_fd g2;
  rc_path : snd (g_path g1) = snd (g_path g2);
  rc_size : g_size g1 = g_size g2;
  rc_want : g_want g1 = g_want g2;
  rc_inp : is_some (b_ptr (g_in g1)) = is_some (b_ptr (g_in g2));
  rc_outp : is_some (b_ptr (g_out g1)) = is_some (b_ptr (g_out g2));
  rc_direct : g_direct g1 = g_direct g2;
  (* zlib 1.4 (B1, 2026-11-12): the handle's two new integer fields, [junk] and [again] (Gz/GzDefs) *)
  rc_junk : g_junk g1 = g_junk g2;
  rc_how : g_how g1 = g_how g2;
  rc_again : g_again g1 = g_again g2;
  rc_start : g_start g1 = g_start g2;
  rc_eof : g_eof g1 = g_eof g2;
  rc_past : g_past g1 = g_past g2;
  rc_level : g_level g1 = g_level g2;
  rc_strategy : g_strategy g1 = g_strategy g2;
  rc_reset : g_reset g1 = g_reset g2;
  rc_skip : g_skip g1 = g_skip g2;
  rc_seek : g_seek g1 = g_seek g2;
  rc_err : g_err g1 = g_err g2;
  rc_msg : option_map snd (g_msg g1) = option_map snd (g_msg g2);
  rc_src : s_src (g_strm g1) = s_src (g_strm g2);
  rc_ain : s_ain (g_strm g1) = s_ain (g_strm g2);
  rc_nout : s_nout (g_strm g1) = s_nout (g_strm g2);
  rc_aout : s_aout (g_strm g1) = s_aout (g_strm g2)
}.

Definition Rz (z1 : gz_z DS1 IS1) (z2 : gz_z DS2 IS2) : Prop :=
  match z1, z2 with
  | ZNone, ZNone => True
  | ZDef d1, ZDef d2 => RD d1 d2
  | ZInf i1, ZInf i2 => RI i1 i2
  | _, _ => False
  end.

End Value.

Section Ranges.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** next_in + avail_in, as an offset into [in] (0 while next_in points into a caller's buffer). *)
Definition in_end (g : G) : nat :=
  match s_src (g_strm g) with
  | SrcIn off => Z.to_nat off + Z.to_nat (s_ain (g_strm g))
  | SrcUser _ _ => 0
  end.

(** next_in points into a caller's buffer (gz_write's large writes), not into [in]. *)
Definition in_user (g : G) : bool :=
  match s_src (g_strm g) with SrcIn _ => false | SrcUser _ _ => true end.

(** The caller's buffer next_in points into ([] while it points into [in]). *)
Definition ubuf (g : G) : list Z :=
  match s_src (g_strm g) with SrcIn _ => [] | SrcUser bs _ => bs end.

(** next_in's offset into whichever buffer it points into ([in_off] is 0 in a caller's buffer). *)
Definition soff (g : G) : Z :=
  match s_src (g_strm g) with SrcIn off => off | SrcUser _ off => off end.

(** Where the pending input ends (next_in + avail_in, as an offset) and in which buffer: deflate's advance keeps
    both, so gz_write's large writes know where the next chunk starts. *)
Definition ssig (g : G) : Z * list Z := (soff g + s_ain (g_strm g), ubuf g).

(** The positions of [in] / [out] the layer reads back. *)
Definition in_rng (g : G) (i : nat) : Prop := (i < in_end g)%nat.
Definition out_rng (g : G) (i : nat) : Prop :=
  (i < Z.to_nat (s_nout (g_strm g)))%nat
  \/ (g_mode g = GZ_READ /\ Z.to_nat (x_next (g_x g)) <= i < Z.to_nat (x_next (g_x g)) + Z.to_nat (x_have (g_x g)))%nat.

(** What keeps the reads inside those ranges (on one state: the integer fields agree, so either side's). *)
Record WF (g : G) : Prop := mkWF {
  wf_xnext : 0 <= x_next (g_x g);
  wf_off : forall off, s_src (g_strm g) = SrcIn off -> 0 <= off;
  (** zlib 1.4 (B1, 2026-11-12): ... and the caller's list holds the pending bytes (Gz/GzWrite.in_short is false:
      1.4's write loops read through in_read, which picks fresh bytes from a short list) *)
  wf_uoff : forall bs off, s_src (g_strm g) = SrcUser bs off ->
    0 <= off /\ (s_ain (g_strm g) = 0 \/ off + s_ain (g_strm g) <= zlen bs);
  (** avail_in below 2^31: deflate's calls (GzEq/GzEqStmt's call_ok) take no more; the API writes at most INT_MAX *)
  wf_ain : 0 <= s_ain (g_strm g) < 2 ^ 31;
  wf_size : 0 <= g_size g < 2 ^ 30;
  wf_want : 0 < g_want g < 2 ^ 30;
  wf_skip : 0 <= g_skip g;
  wf_have : 0 <= x_have (g_x g) <= 2 * g_size g;
  wf_whave : g_mode g <> GZ_READ -> x_have (g_x g) = 0;
  wf_nout : 0 <= s_nout (g_strm g);
  (** zlib 1.4 (B1, 2026-11-12): a READ handle's pending input lies in [in]'s first [size] bytes; a write
      handle's may reach into the second half (gzprintf, before it vacates): wf_inroomw below *)
  wf_inroom : forall off, s_src (g_strm g) = SrcIn off -> g_mode g = GZ_READ ->
    off + s_ain (g_strm g) <= g_size g;
  wf_fresh : g_size g = 0 -> in_end g = 0%nat /\ s_nout (g_strm g) = 0;
  wf_def : forall d, s_z (g_strm g) = ZDef d -> 0 < g_size g /\ 0 <= s_aout (g_strm g) <= g_size g;
  (** [in] holds at least [size] bytes (writing: 2 want; reading: want) *)
  wf_inlen : 0 < g_size g -> (Z.to_nat (g_size g) <= length (b_data (g_in g)))%nat;
  (** ... and twice that when writing (gzprintf writes up to [size] bytes after the pending input) *)
  wf_inlen2 : g_mode g <> GZ_READ -> 0 < g_size g -> (Z.to_nat (2 * g_size g) <= length (b_data (g_in g)))%nat;
  (** zlib 1.4 (B1, 2026-11-12): the pending input of any handle lies in [in]'s first 2 * size bytes *)
  wf_inroomw : forall off, s_src (g_strm g) = SrcIn off -> off + s_ain (g_strm g) <= 2 * g_size g
}.

(** A write into a list never shortens it. *)
Lemma length_lput_ge : forall l off bs, (length l <= length (lput l off bs))%nat.
Proof.
  intros l off bs. unfold lput. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma soff_nonneg : forall g, WF g -> 0 <= soff g.
Proof.
  intros g W. unfold soff. destruct (s_src (g_strm g)) as [off|bs off] eqn:E;
    [exact (wf_off _ W off E) | exact (proj1 (wf_uoff _ W bs off E))].
Qed.

(** zlib 1.4 (B1, 2026-11-12): a well-formed state's source is never short, so Gz/GzWrite.in_read is the plain read. *)
Lemma wf_long : forall g, WF g -> GzWrite.in_short g = false.
Proof.
  intros g W. unfold GzWrite.in_short. destruct (s_src (g_strm g)) as [off|bs off] eqn:E; [reflexivity|].
  destruct (wf_uoff _ W bs off E) as [_ [H|H]].
  - rewrite H. reflexivity.
  - apply andb_false_iff. right. apply Z.ltb_ge. exact H.
Qed.


(** next_in in [in]: the pending input lies inside its first [size] bytes. *)
(** zlib 1.4 (B1, 2026-11-12): 2 * size on any handle; size on a read handle ([in_room_rd]). *)
Lemma in_room : forall g, WF g -> in_user g = false -> 0 <= in_off g /\ in_off g + s_ain (g_strm g) <= 2 * g_size g.
Proof.
  intros g W E. unfold in_user, in_off in *. destruct (s_src (g_strm g)) as [off|bs off] eqn:Es; [|discriminate].
  split; [exact (wf_off _ W off Es) | exact (wf_inroomw _ W off Es)].
Qed.

Lemma in_room_rd : forall g, WF g -> in_user g = false -> g_mode g = GZ_READ ->
  0 <= in_off g /\ in_off g + s_ain (g_strm g) <= g_size g.
Proof.
  intros g W E Em. unfold in_user, in_off in *. destruct (s_src (g_strm g)) as [off|bs off] eqn:Es; [|discriminate].
  split; [exact (wf_off _ W off Es) | exact (wf_inroom _ W off Es Em)].
Qed.

(** next_in in [in]: its offset there is the stream's offset. *)
Lemma in_off_soff : forall g, in_user g = false -> in_off g = soff g.
Proof.
  intros g. unfold in_user, in_off, soff. destruct (s_src (g_strm g)); intros E; [reflexivity | discriminate E].
Qed.

(** next_in in a caller's buffer: what is left to read there. *)
Lemma zlen_in_avail_user : forall g, in_user g = true -> 0 <= soff g ->
  zlen (in_avail g) = Z.min (Z.max 0 (s_ain (g_strm g))) (Z.max 0 (zlen (ubuf g) - soff g)).
Proof.
  intros g E Ho. unfold in_user, soff, ubuf, in_avail in *. destruct (s_src (g_strm g)) as [off|bs off]; [discriminate|].
  unfold lsub, zlen. rewrite length_firstn, length_skipn. lia.
Qed.

End Ranges.

Section RG.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).

Record RG (g1 : G1) (g2 : G2) : Prop := mkRG {
  rg_c : RGc g1 g2;
  rg_z : Rz RD RI (s_z (g_strm g1)) (s_z (g_strm g2));
  rg_in : agrees (in_rng g1) (b_data (g_in g1)) (b_data (g_in g2));
  rg_out : agrees (out_rng g1) (b_data (g_out g1)) (b_data (g_out g2));
  rg_wf : WF g1
}.

Definition RGo (f1 : option G1) (f2 : option G2) : Prop :=
  match f1, f2 with None, None => True | Some g1, Some g2 => RG g1 g2 | _, _ => False end.

(** The ranges read only integer fields, so they move across [RGc]. *)

(** What the layer reads of [in] is the same on both sides. *)
Lemma in_avail_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> in_avail g2 = in_avail g1.
Proof.
  intros g1 g2 [C _ Hin _ _]. unfold in_avail. rewrite <- (rc_src _ _ C), <- (rc_ain _ _ C).
  destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [| reflexivity].
  symmetry. apply (agrees_lsub _ _ _ _ _ Hin). intros i Hi. unfold in_rng, in_end. rewrite Es. lia.
Qed.

(** Where next_in points is the same on both sides. *)
Lemma in_off_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> in_off g2 = in_off g1.
Proof. intros g1 g2 [C _ _ _ _]. unfold in_off. rewrite <- (rc_src _ _ C). reflexivity. Qed.

Lemma in_user_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> in_user g2 = in_user g1.
Proof. intros g1 g2 [C _ _ _ _]. unfold in_user. rewrite <- (rc_src _ _ C). reflexivity. Qed.

Lemma ssig_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> ssig g2 = ssig g1.
Proof.
  intros g1 g2 [C _ _ _ _]. unfold ssig, ubuf, soff. rewrite <- (rc_src _ _ C), <- (rc_ain _ _ C). reflexivity.
Qed.

(** zlib 1.4 (B1, 2026-11-12): neither side of two related states has a short source. *)
Lemma in_short_rg1 : forall (g1 : G1) (g2 : G2), RG g1 g2 -> GzWrite.in_short g1 = false.
Proof. intros g1 g2 H. exact (wf_long g1 (rg_wf _ _ H)). Qed.

Lemma in_short_rg2 : forall (g1 : G1) (g2 : G2), RG g1 g2 -> GzWrite.in_short g2 = false.
Proof.
  intros g1 g2 H. rewrite <- (in_short_rg1 g1 g2 H). destruct H as [C _ _ _ _].
  unfold GzWrite.in_short. rewrite <- (rc_src _ _ C), <- (rc_ain _ _ C). reflexivity.
Qed.

End RG.

(* ------------------------------------------------------------------------- *)
(* The monadic relation and the effects                                      *)
(* ------------------------------------------------------------------------- *)

Definition Rsome {A B} (o1 : option A) (o2 : option B) : Prop :=
  match o1, o2 with None, None | Some _, Some _ => True | _, _ => False end.

Definition Rsum {A B C D} (R1 : A -> B -> Prop) (R2 : C -> D -> Prop) (x : A + C) (y : B + D) : Prop :=
  match x, y with inl a, inl b => R1 a b | inr c, inr d => R2 c d | _, _ => False end.

(** A raw syscall result: the same on both sides, and a count or a negated errno. *)
Definition Rsys (r1 r2 : Z) : Prop := r1 = r2 /\ -4095 <= r1.
(** write(fd, bs): no more than [bs]. *)
Definition Rsysw (bs : list Z) (r1 r2 : Z) : Prop := Rsys r1 r2 /\ r1 <= zlen bs.

(** read(fd, n): the same on both sides; a negated errno, or at most [n] bytes. *)
Definition Rsysr (n : Z) (r1 r2 : Z * list Z) : Prop :=
  (* zlib 1.4, minigzip (             S1, 2026-11-12): a read may answer an errno, as at 1.3.1, but never EAGAIN
     (1.4's gz_load turns EAGAIN into a stall, [again] = 1, which this kit does not walk; no file the harnesses
     open answers it: Gz/GzDefs's note at [blocked]).  The donor edition (            's B1 / B2, gzio) had "a read
     answers no errno" here (0 <= fst r1): true of gzio's instance, whose read always answers (0, []); NOT of
     minigzip's, where read(fd) answers -EBADF / -EISDIR / -EINVAL on a handle that is not a readable file
     (GzInst/GzStW.read_resW).  The corner that made the donor ask for it (gz_fetch's COPY arm after a load that
     failed with bytes already read) is [unr] in Gz/GzRead since S2's g7-copy-unr. *)
  r1 = r2 /\ -4095 <= fst r1 /\ fst r1 <> - EAGAIN /\ (0 <= fst r1 -> fst r1 <= n /\ fst r1 = zlen (snd r1)).

(** open(path, fl, md): the same fd, or both failed.  A refused open may answer any of lps's injected errnos on one
    side and another on the other; no caller reads which. *)
Definition Ropen (r1 r2 : Z) : Prop := (0 <= r1 -> r1 = r2) /\ (r1 < 0 <-> r2 < 0) /\ -4095 <= r1 /\ -4095 <= r2.

(** A name whose open the instances answer alike: not empty, under PATH_MAX (4096) bytes, and not ".". *)
Definition open_pathb (path : list Z) : bool :=
  match path with
  | [] => false
  | [c] => negb (c mod 256 =? 46)
  | _ => Nat.ltb (length path) 4096
  end.

Section Hyps.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable ops1 : gz_ops M1 p1 DS1 IS1.
Variable ops2 : gz_ops M2 p2 DS2 IS2.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Variable RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop.
Arguments RM {A B}.

(** deflate(strm, flush)'s four results, and inflate's five. *)
Definition dz_st {DS} (r : DS * Z * list Z * Z) : DS := fst (fst (fst r)).
Definition dz_used {DS} (r : DS * Z * list Z * Z) : Z := snd (fst (fst r)).
Definition dz_out {DS} (r : DS * Z * list Z * Z) : list Z := snd (fst r).
Definition dz_rc {DS} (r : DS * Z * list Z * Z) : Z := snd r.
Definition iz_st {IS} (r : IS * Z * list Z * Z * option (list Z)) : IS := fst (fst (fst (fst r))).
Definition iz_used {IS} (r : IS * Z * list Z * Z * option (list Z)) : Z := snd (fst (fst (fst r))).
Definition iz_out {IS} (r : IS * Z * list Z * Z * option (list Z)) : list Z := snd (fst (fst r)).
Definition iz_rc {IS} (r : IS * Z * list Z * Z * option (list Z)) : Z := snd (fst r).
Definition iz_msg {IS} (r : IS * Z * list Z * Z * option (list Z)) : option (list Z) := snd r.

(** What the two instances must meet, effect by effect.  [RD] / [RI] may carry a state invariant of the plain
    side: the bounds clauses read only [RD] / [RI]. *)
Record RelHyps : Prop := {
  rh_ret : forall A B (R : A -> B -> Prop) a b, R a b -> RM R (gret ops1 a) (gret ops2 b);
  rh_bind : forall A B C D (Ra : A -> B -> Prop) (Rc : C -> D -> Prop) m1 m2 f1 f2,
    RM Ra m1 m2 -> (forall a b, Ra a b -> RM Rc (f1 a) (f2 b)) -> RM Rc (gbind ops1 m1 f1) (gbind ops2 m2 f2);
  rh_unr : forall A B (R : A -> B -> Prop) (m2 : M2 B), RM R (gunr ops1 (A := A)) m2;
  rh_unr_bind : forall A B C (R : B -> C -> Prop) (k : A -> M1 B) (m2 : M2 C), RM R (gbind ops1 (gunr ops1) k) m2;
  rh_mono : forall A B (R R' : A -> B -> Prop) m1 m2, RM R m1 m2 -> (forall a b, R a b -> R' a b) -> RM R' m1 m2;
  (** bind is associative on each side (so a bind's head is never a bind: its facts reach the rest) *)
  rh_assoc1 : forall A B C D (R : C -> D -> Prop) (m : M1 A) (f : A -> M1 B) (k : B -> M1 C) (m2 : M2 D),
    RM R (gbind ops1 m (fun x => gbind ops1 (f x) k)) m2 -> RM R (gbind ops1 (gbind ops1 m f) k) m2;
  rh_assoc2 : forall A B C D (R : C -> D -> Prop) (m1 : M1 C) (m : M2 A) (f : A -> M2 B) (k : B -> M2 D),
    RM R m1 (gbind ops2 m (fun x => gbind ops2 (f x) k)) -> RM R m1 (gbind ops2 (gbind ops2 m f) k);
  rh_malloc : forall n, RM Rsome (gmalloc ops1 n) (gmalloc ops2 n);
  rh_free : forall o1 o2, RM (fun _ _ => True) (gfree ops1 o1) (gfree ops2 o2);
  rh_fresh : forall q1 q2 n, RM (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n) (gfresh ops1 q1 n) (gfresh ops2 q2 n);
  rh_write : forall fd bs, RM (Rsysw bs) (gsys_write ops1 fd bs) (gsys_write ops2 fd bs);
  rh_read : forall fd n, RM (Rsysr n) (gsys_read ops1 fd n) (gsys_read ops2 fd n);
  rh_lseek : forall fd off w, RM Rsys (gsys_lseek ops1 fd off w) (gsys_lseek ops2 fd off w);
  rh_close : forall fd, RM Rsys (gsys_close ops1 fd) (gsys_close ops2 fd);
  rh_open : forall path fl md, open_pathb path = true ->
    RM Ropen (gsys_open ops1 path fl md) (gsys_open ops2 path fl md);
  rh_fcntl : forall fd c a, RM Rsys (gsys_fcntl ops1 fd c a) (gsys_fcntl ops2 fd c a);
  rh_strerror : forall e, gstrerror ops1 e = gstrerror ops2 e;
  rh_vsnprintf : forall f a, gvsnprintf ops1 f a = gvsnprintf ops2 f a;
  rh_d_init2 : forall lv sg, RM (Rsum RD eq) (gd_init2 ops1 lv sg) (gd_init2 ops2 lv sg);
  rh_d_deflate : forall d1 d2 inb ao fl, RD d1 d2 -> zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> 0 <= fl <= Z_BLOCK ->
    let r1 := gd_deflate ops1 d1 inb ao fl in let r2 := gd_deflate ops2 d2 inb ao fl in
    RD (dz_st r1) (dz_st r2) /\ dz_used r1 = dz_used r2 /\ dz_out r1 = dz_out r2 /\ dz_rc r1 = dz_rc r2
    /\ 0 <= dz_used r1 <= zlen inb /\ zlen (dz_out r1) <= ao
    (** a call short of Z_FINISH that is not refused and leaves room in the output uses all its input (on a
        finished stream deflate refuses any flush but Z_FINISH with Z_STREAM_ERROR) *)
    /\ (fl <> Z_FINISH -> dz_rc r1 <> Z_STREAM_ERROR -> zlen (dz_out r1) < ao -> dz_used r1 = zlen inb);
  rh_d_reset : forall d1 d2, RD d1 d2 -> RD (gd_reset ops1 d1) (gd_reset ops2 d2);
  rh_d_params : forall d1 d2 ao lv sg, RD d1 d2 -> 0 <= ao < 2 ^ 31 ->
    let r1 := gd_params ops1 d1 ao lv sg in let r2 := gd_params ops2 d2 ao lv sg in
    RD (fst (fst r1)) (fst (fst r2)) /\ snd (fst r1) = snd (fst r2) /\ snd r1 = snd r2
    /\ zlen (snd (fst r1)) <= ao;
  rh_d_end : forall d1 d2, RD d1 d2 -> RM eq (gd_end ops1 d1) (gd_end ops2 d2);
  rh_i_init2 : RM (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2);
  (* zlib 1.4 (B1, 2026-11-12): [gi_inflate] runs in the monad (Gz/GzOps: inflate allocates its window on its first
     output), so its five results relate under [RM]; the conjuncts are those of the 1.3.1 pure statement *)
  rh_i_inflate : forall i1 i2 inb ao, RI i1 i2 ->
    RM (fun r1 r2 =>
          RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
          /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
       (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao);
  rh_i_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2);
  rh_i_end : forall i1 i2, RI i1 i2 -> RM eq (gi_end ops1 i1) (gi_end ops2 i2)
}.

End Hyps.
