(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWComp — gz_comp's deflate loop on the instance (gzio model side, D's write half)

    [GzWrite.gz_dloop]: write out [out] when it is full or when flushing, then deflate the pending input into the
    rest of [out]; again while a round wrote something.  On [GzInst.GzSt.gzops] at any deflate function [d_deflate]
    that satisfies the deflate laws [HDEF] and [HQUIET] below (the model twins of the B3 facts and
    ' E1 output budget [dbud] and E2), [mw_dloop]: the loop reaches neither [unr] nor its
    Z_STREAM_ERROR branch, ends with no input pending, and the write fd's file plus the handle's pending output and
    three times the budget stay under the cap.
    - E1: a call writes at most what [dbud d + DK * used] falls by, plus [FK] at Z_PARTIAL_FLUSH, Z_SYNC_FLUSH and
      Z_FULL_FLUSH ([fcost]: zlib's empty-block markers).  E2 ([quiet]): at those flushes, after a call that left
      room in [out], a call with no input writes nothing.
    - Flush 0, 4, 5: a round that writes something lowers [dbud d + DK * avail_in] by at least one.
    - Flush 1-3 ([fl13]): with [8 <= size], a full round at [have >= 8] lowers it by at least [have - FK >= 3]
      while writing [have]; the first round (at a small [have]), a round that leaves room, and the quiet round
      after it each cost at most [FK] more.  The loop's allowance [dla] carries these, and the cap weights the
      budget by 3.
    - [dlive d = true]: the stream is not finished (on the instance, a test of its status, so a [bool]); deflate
      keeps it unless flushing with Z_FINISH ((i)), and a finished
      stream has no input left ((ii)).  With it, the return code is Z_OK / Z_STREAM_END / Z_BUF_ERROR ((iii)), and a
      round that writes nothing has used all the input (all_in, buf_error). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzMW Require Import MWMove MWLoops MWError.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH: the flushes that pay E1's marker charge. *)
Definition fl13 (fl : Z) : bool := (fl =? 1) || (fl =? 2) || (fl =? 3).

Lemma fl13_true : forall fl, fl13 fl = true -> fl = 1 \/ fl = 2 \/ fl = 3.
Proof.
  unfold fl13. intros fl H. apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|];
    apply Z.eqb_eq in H; lia.
Qed.

Lemma have_cases : forall a sz h, 8 <= sz -> 0 <= a -> h = (if a =? 0 then sz else a) ->
  ((0 <? a) && (a <? 8) = true /\ 1 <= h) \/ ((0 <? a) && (a <? 8) = false /\ 8 <= h).
Proof.
  intros a sz h Hs Ha Hh. destruct (Z.eqb_spec a 0) as [E|E]; cbv iota in Hh.
  - right. subst a h. split; [reflexivity | lia].
  - destruct (Z.ltb_spec a 8) as [L|L].
    + left. replace (0 <? a) with true by (symmetry; apply Z.ltb_lt; lia). split; [reflexivity | lia].
    + right. rewrite andb_false_r. split; [reflexivity | lia].
Qed.

(** next_in moved on by [k] ([in_advance]'s source). *)
Definition src_adv (s : gz_src) (k : Z) : gz_src :=
  match s with SrcIn off => SrcIn (off + k) | SrcUser bs off => SrcUser bs (off + k) end.

Lemma src_adv_adv : forall s a b, src_adv (src_adv s a) b = src_adv s (a + b).
Proof. intros [off|bs off] a b; cbn; f_equal; lia. Qed.

Lemma src_adv_0 : forall s, src_adv s 0 = s.
Proof. intros [off|bs off]; cbn; f_equal; lia. Qed.

Lemma in_off_advance : forall {ptr DS IS : Type} (g : gzst ptr DS IS) k,
  0 <= in_off g -> 0 <= k -> 0 <= in_off (in_advance k g).
Proof. intros ptr DS IS g k Ho Hk. unfold in_off, in_advance in *. cbn. destruct (s_src (g_strm g)); cbn in *; lia. Qed.

Section Marks.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.

(** E1's per-call marker charge. *)
Definition fcost (fl : Z) : Z := if fl13 fl then FK else 0.

Lemma fcost_rng : forall fl, 0 <= fcost fl <= FK.
Proof. intros fl. unfold fcost. destruct (fl13 fl); lia. Qed.

(** The deflate loop's allowance for the marker charges still to come: none at flush 0, 4, 5; at flush 1-3, [FK]
    before the quiet round ([q]), else [2 * FK], and [FK] more while [out]'s room is below 8 (a full round there may
    lower the budget by less than it writes). *)
Definition dla (q : bool) (aout fl : Z) : Z :=
  if fl13 fl then (if q then FK else 2 * FK + (if (0 <? aout) && (aout <? 8) then FK else 0)) else 0.

Lemma dla_nn : forall q a fl, 0 <= dla q a fl.
Proof.
  intros q a fl. unfold dla. destruct (fl13 fl), q, ((0 <? a) && (a <? 8)); cbn [andb]; lia.
Qed.

Lemma fcost_le_dla : forall q a fl, fcost fl <= dla q a fl.
Proof.
  intros q a fl. unfold fcost, dla. destruct (fl13 fl), q, ((0 <? a) && (a <? 8)); cbn [andb]; lia.
Qed.

Lemma dla_false_le : forall a fl, dla false a fl <= 3 * fcost fl.
Proof.
  intros a fl. unfold fcost, dla. destruct (fl13 fl), ((0 <? a) && (a <? 8)); cbn [andb]; lia.
Qed.

End Marks.

Section Comp.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation dblk := (dblk dblocks).

(** The deflate state's invariant, its "not finished", and its output budget (E1's dbudget) with E1's constants. *)
Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.

(** The deflate laws: deflate on a stream with its invariant, live or finishing (B3's facts on the model, E1), for
    any input list (the instance reads it mod 256, [GzW.DInstance.dcall]). *)
Definition defl_post (d : DS) (inb : list Z) (ao fl : Z) (r : DS * Z * list Z * Z) : Prop :=
  let '(d', used, outb, rc) := r in
  dsinv d' /\ dblk d' = dblk d
  /\ (fl <> Z_FINISH -> dlive d = true -> dlive d' = true)
  /\ 0 <= used <= zlen inb /\ zlen outb <= ao
  /\ 0 <= dbud d' /\ zlen outb + dbud d' <= dbud d + DK * used + fcost FK fl
  /\ (rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR)
  /\ ((rc = Z_OK \/ rc = Z_STREAM_END) -> zlen outb < ao -> used = zlen inb)
  /\ (rc = Z_BUF_ERROR -> dlive d = true -> inb = [])
  /\ (dlive d' = false -> (dlive d = true \/ inb = []) -> used = zlen inb).

Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post d inb ao fl (d_deflate d inb ao fl).

(** E2: a call with no input at [fl] writes nothing, at any room. *)
Definition quiet (d : DS) (fl : Z) : Prop :=
  forall ao', 0 < ao' < 2 ^ 31 -> let '(_, _, outb, _) := d_deflate d [] ao' fl in outb = [].

Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d1 fl.

(** Enough fuel for every loop of the gz layer. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

(* ------------------------------------------------------------------------- *)
(* The loop's handle                                                         *)
(* ------------------------------------------------------------------------- *)

(** next_in's offset into [in] is not negative (MHandle.z_ok), and the pending input, if any, lies inside its
    buffer. *)
Definition src_room0 (g : G) : Prop := 0 <= in_off g /\ (s_ain (g_strm g) <> 0 -> src_room g).

(**       such a handle is not stale (its reads pick nothing). *)
Lemma mw_src_room0_long : forall (g : G), src_room0 g -> in_short g = false.
Proof.
  intros g [_ Hr]. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - unfold in_short. rewrite E. destruct (s_src (g_strm g)); reflexivity.
  - exact (mw_src_room_long g (Hr E)).
Qed.

Lemma mw_avail_len0 : forall (g : G), 0 <= s_ain (g_strm g) -> src_room0 g -> zlen (in_avail g) = s_ain (g_strm g).
Proof.
  intros g Ha Hr. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - unfold in_avail, lsub. destruct (s_src (g_strm g)); rewrite E; reflexivity.
  - apply mw_in_avail_len; [exact Ha | exact (proj2 Hr E)].
Qed.

Lemma in_avail_nil : forall (g : G), s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros g E. unfold in_avail, lsub. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

Lemma mw_src_room0_advance : forall (g : G) k, 0 <= k <= s_ain (g_strm g) -> src_room0 g -> src_room0 (in_advance k g).
Proof.
  intros g k Hk [Ho Hr]. split.
  - unfold in_off, in_advance in *. cbn. destruct (s_src (g_strm g)); cbn in *; lia.
  - intros Hne. apply mw_src_room_advance; [exact Hk|]. apply Hr. intros E. apply Hne.
    change (s_ain (g_strm g) - k = 0). lia.
Qed.

(** The handle's shape inside gz_comp's loop. *)
Definition dl_ok (g : G) : Prop :=
  8 <= g_size g < 2 ^ 31 /\ zlen (b_data (g_out g)) = g_size g
  /\ 0 <= x_next (g_x g) <= s_nout (g_strm g) /\ 0 <= s_aout (g_strm g)
  /\ s_nout (g_strm g) + s_aout (g_strm g) = g_size g
  /\ 0 <= s_ain (g_strm g) < 2 ^ 31 /\ src_room0 g /\ fd_rangeb (g_fd g) = true.

(** What the loop keeps: everything but the stream, [out]'s bytes and x.next. *)
Definition dl_keep (g g' : G) : Prop :=
  g_self g' = g_self g /\ x_have (g_x g') = x_have (g_x g) /\ x_pos (g_x g') = x_pos (g_x g)
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_size g' = g_size g
  /\ g_want g' = g_want g /\ g_in g' = g_in g /\ b_ptr (g_out g') = b_ptr (g_out g)
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_eof g' = g_eof g
  /\ g_past g' = g_past g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ g_err g' = g_err g /\ g_msg g' = g_msg g
  (* [again] as it was, or cleared by a write-out (MWLoops' wl_again), which
     MWCompTop's wc_after_loop needs for gz_ok's 26th conjunct *)
  /\ (g_again g' = g_again g \/ g_again g' = 0).

(** A write-out's [again] (MWLoops' wl_again): as it was, or 0. *)
Lemma wl_again_or : forall (g : G) d, wl_again d g = g_again g \/ wl_again d g = 0.
Proof. intros g d. unfold wl_again. destruct (d =? 0); [left | right]; reflexivity. Qed.

Lemma dl_keep_refl : forall g, dl_keep g g.
Proof. intros g. repeat split. left. reflexivity. Qed.

Lemma dl_keep_trans : forall g1 g2 g3, dl_keep g1 g2 -> dl_keep g2 g3 -> dl_keep g1 g3.
Proof.
  intros g1 g2 g3 H1 H2. unfold dl_keep in *.
  destruct H1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
                  & A20 & A21 & A22 & A23).
  destruct H2 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19
                  & B20 & B21 & B22 & B23).
  repeat split; try congruence.
  destruct B23 as [B23|B23]; [destruct A23 as [A23|A23]; [left | right]; congruence | right; exact B23].
Qed.

(** The pending output, and the loop's measure. *)
Definition pend (g : G) : Z := s_nout (g_strm g) - x_next (g_x g).
Definition zbud (g : G) : Z := match s_z (g_strm g) with ZDef d => dbud d | _ => 0 end.

(** The quiet round's facts: flush 1-3, no input, and E2's "writes nothing". *)
Definition qok (q : bool) (d : DS) (g : G) (fl : Z) : Prop :=
  q = true -> fl13 fl = true /\ s_ain (g_strm g) = 0 /\ quiet d fl.

Lemma mw_lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof.
  intros l off bs Ho Hl. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

(** After the write-out: x.next at next_out, and [out] reset when it was full. *)
Lemma dl_ok_written : forall (g : G), dl_ok g -> dl_ok (set_xnext (s_nout (g_strm g)) g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  split; [exact H1|]. split; [exact H2|]. split; [cbn; lia|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|]. split; [exact H7 | exact H8].
Qed.

Lemma dl_ok_reset : forall (g : G) v, dl_ok g ->
  dl_ok (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext v g)))).
Proof.
  intros g v (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  split; [exact H1|]. split; [exact H2|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; lia|].
  split; [exact H6|]. split; [exact H7 | exact H8].
Qed.

Lemma dl_keep_xnext : forall (g : G) v, dl_keep g (set_xnext v g).
Proof. intros g v. repeat split. left. reflexivity. Qed.

Lemma dl_keep_outreset : forall (g : G) v, dl_keep g (set_xnext 0 (set_nout 0 (set_aout v g))).
Proof. intros g v. repeat split. left. reflexivity. Qed.

Lemma dl_keep_round : forall (g : G) outb used z,
  dl_keep g (out_put outb (in_advance used (set_z z g))).
Proof. intros g outb used z. repeat split. left. reflexivity. Qed.

(** The loop, from any round: no [unr], no Z_STREAM_ERROR, the input used up, the file and what is left under the
    cap.  [q]: this round is the quiet one (flush 1-3, after a round that left room). *)
Lemma mw_dloop : forall (n : nat) X (g : G) d s0 C flush prev q,
  dl_ok g -> s_z (g_strm g) = ZDef d -> dsinv d -> 0 <= dbud d ->
  (dlive d = true \/ flush = Z_FINISH) -> (dlive d = true \/ s_ain (g_strm g) = 0) -> 0 <= flush <= Z_BLOCK ->
  qok q d g flush ->
  dbud d + DK * s_ain (g_strm g) + dla FK q (s_aout (g_strm g)) flush < Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true ->
  flen s0 (g_fd g) + pend g + 3 * (dbud d + DK * s_ain (g_strm g) + dla FK q (s_aout (g_strm g)) flush) <= C ->
  C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (gz_dloop gops gfuel n g flush prev)
        (fun r s mo => own_g X s mo /\ snd r = 0 /\ dl_ok (fst r) /\ dl_keep g (fst r) /\ s_ain (g_strm (fst r)) = 0
           /\ s_src (g_strm (fst r)) = src_adv (s_src (g_strm g)) (s_ain (g_strm g))
           /\ (exists d', s_z (g_strm (fst r)) = ZDef d' /\ dsinv d' /\ dblk d' = dblk d /\ 0 <= dbud d'
               /\ (flush <> Z_FINISH -> dlive d = true -> dlive d' = true)
               /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + pend (fst r) + 3 * dbud d' <= C)
           /\ wmove (g_fd g) s0 s).
Proof.
  induction n as [|n IH]; intros X g d s0 C flush prev q Hok Hz Hinv Hb0 Hlf Hla Hfl Hq Hn H0 HC HW.
  { exfalso. cbn in Hn. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hok)))))) as Ha.
    pose proof (dla_nn FK FK_rng q (s_aout (g_strm g)) flush). nia. }
  pose proof Hok as (Hsz & Hol & Hxn & Hao & Hna & Hain & Hsr & Hfd).
  pose proof (dla_nn FK FK_rng q (s_aout (g_strm g)) flush) as HA0.
  assert (HM0 : 0 <= DK * s_ain (g_strm g)) by nia.
  cbn [gz_dloop]. cbv zeta. cbn [gbind gret gunr gzops].
  (* the write-out phase *)
  set (wo := (s_aout (g_strm g) =? 0) || (negb (flush =? Z_NO_FLUSH)
                                           && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)))).
  eapply mspec_bind with (Q1 := fun p s mo => own_g X s mo /\ snd p = 0 /\ dl_ok (fst p) /\ dl_keep g (fst p)
      /\ s_z (g_strm (fst p)) = ZDef d /\ s_ain (g_strm (fst p)) = s_ain (g_strm g)
      /\ s_src (g_strm (fst p)) = s_src (g_strm g) /\ 0 < s_aout (g_strm (fst p))
      /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + pend (fst p) = flen s0 (g_fd g) + pend g
      /\ s_aout (g_strm (fst p)) = (if s_aout (g_strm g) =? 0 then g_size g else s_aout (g_strm g))
      /\ wmove (g_fd g) s0 s).
  { destruct wo eqn:Ewo.
    - eapply mspec_bind.
      { apply (mw_wloop strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
                 gfuel X g s0 C); [exact Hfd | lia | unfold pend in *; lia | unfold GZ_MAXPUT; lia | lia | exact H0
                                  | unfold pend in HC; lia | exact HW]. }
      intros [g1 r1]. apply mspec_pointwise. intros s1 mo1 (Ho1 & Er & Hr1 & Hl1 & Hm1). injection Er as -> ->.
      change (0 =? -1) with false. cbv iota.
      (* 1.4: the write-out cleared [again] (MWLoops' wl_again) *)
      cbn [set_xnext set_again set_x g_strm g_x s_aout x_have x_pos].
      destruct (Z.eqb_spec (s_aout (g_strm g)) 0) as [Ea|Na].
      + apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Ho1|]. split; [reflexivity|].
        split; [exact (dl_ok_reset g (s_nout (g_strm g)) Hok)|].
        split; [repeat split; exact (wl_again_or g (s_nout (g_strm g) - x_next (g_x g)))|].
        split; [exact Hz|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|].
        split; [exact Hr1|]. split; [unfold pend in *; cbn; lia|]. split; [reflexivity | exact Hm1].
      + apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Ho1|]. split; [reflexivity|].
        split; [exact (dl_ok_written (set_again (wl_again (s_nout (g_strm g) - x_next (g_x g)) g) g) Hok)|].
        split; [repeat split; exact (wl_again_or g (s_nout (g_strm g) - x_next (g_x g)))|].
        split; [exact Hz|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|].
        split; [exact Hr1|]. split; [unfold pend in *; cbn; lia|]. split; [reflexivity | exact Hm1].
    - apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd].
      assert (Hpos : 0 < s_aout (g_strm g))
        by (unfold wo in Ewo; destruct (Z.eqb_spec (s_aout (g_strm g)) 0) as [E|E]; [discriminate Ewo | lia]).
      split; [exact Ho|]. split; [reflexivity|]. split; [exact Hok|]. split; [apply dl_keep_refl|].
      split; [exact Hz|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hpos|].
      split; [exact H0|]. split; [lia|].
      replace (s_aout (g_strm g) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      split; [reflexivity | apply wmove_refl]. }
  intros [g2 r2]. apply mspec_pointwise.
  intros s1 mo1 (Ho1 & Er2 & Hok2 & Hk2 & Hz2 & Ea2 & Es2 & Hao2 & H01 & Hl1 & Hhave & Hm1).
  cbn [fst snd] in *. subst r2.
  change (0 =? -1) with false. cbv iota. rewrite Hz2. cbv zeta. cbn [gd_deflate gzops].
  pose proof Hok2 as (Hsz2 & Hol2 & Hxn2 & Hao2' & Hna2 & Hain2 & Hsr2 & Hfd2).
  rewrite (in_read_long gops _ g2 _ (mw_src_room0_long g2 Hsr2)). cbv beta.
  assert (Hfd_eq : g_fd g2 = g_fd g) by (apply Hk2).
  assert (Hav2 : zlen (in_avail g2) = s_ain (g_strm g2)) by (apply mw_avail_len0; [lia | exact Hsr2]).
  assert (Hlen2 : zlen (in_avail g2) < 2 ^ 31) by lia.
  pose proof (HDEF d (in_avail g2) (s_aout (g_strm g2)) flush Hinv Hlf Hfl Hlen2 ltac:(lia)) as HD.
  pose proof (HQUIET d (in_avail g2) (s_aout (g_strm g2)) flush Hinv Hlf Hfl Hlen2 ltac:(lia)) as HQ.
  assert (HQn : q = true ->
                let '(_, _, outb, _) := d_deflate d (in_avail g2) (s_aout (g_strm g2)) flush in outb = []).
  { intros Eq. destruct (Hq Eq) as (_ & Ha0 & Hqt). rewrite (in_avail_nil g2) by lia. unfold quiet in Hqt.
    apply Hqt. lia. }
  destruct (d_deflate d (in_avail g2) (s_aout (g_strm g2)) flush) as [[[d' used] outb] rc] eqn:Edf.
  cbv beta iota in HQ, HQn.
  unfold defl_post in HD.
  destruct HD as (Hinv' & Hdb & Hlive & Hused & Hob & Hb0' & HE1 & Hrc & Hallin & Hbuf & Hfin).
  rewrite Hav2 in Hused, Hallin, Hfin.
  assert (Hob0 : 0 <= zlen outb) by (unfold zlen; lia).
  replace (rc =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; unfold Z_STREAM_ERROR, Z_OK, Z_STREAM_END,
                                                Z_BUF_ERROR in *; lia).
  cbv iota.
  set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
  assert (Ea3 : s_aout (g_strm g3) = s_aout (g_strm g2) - zlen outb) by reflexivity.
  assert (Ein3 : s_ain (g_strm g3) = s_ain (g_strm g2) - used) by reflexivity.
  assert (Ez3 : s_z (g_strm g3) = ZDef d') by reflexivity.
  assert (Hk3 : dl_keep g2 g3) by apply dl_keep_round.
  assert (Hpend3 : pend g3 = pend g2 + zlen outb) by (unfold pend, g3; cbn; lia).
  assert (Hok3 : dl_ok g3).
  { unfold dl_ok. unfold g3. cbn [out_put in_advance set_z set_ain set_src set_strm set_aout set_nout set_outb set_out
                                  g_strm g_size g_out g_in g_x g_fd b_data s_nout s_aout s_ain s_src].
    split; [lia|]. split; [rewrite mw_lput_len by lia; exact Hol2|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [apply (mw_src_room0_advance (set_z (ZDef d') g2) used); [cbn; lia | exact Hsr2]|].
    exact Hfd2. }
  (* a round that leaves room in [out] has used all the input *)
  assert (Hroom : zlen outb < s_aout (g_strm g2) -> used = s_ain (g_strm g2)).
  { intros Hlt. destruct Hrc as [Hr|[Hr|Hr]].
    - apply Hallin; [left; exact Hr | exact Hlt].
    - apply Hallin; [right; exact Hr | exact Hlt].
    - destruct Hla as [Hl|Hl].
      + pose proof Hav2 as L. rewrite (Hbuf Hr Hl) in L. change (zlen (@nil Z)) with 0 in L. lia.
      + lia. }
  destruct (Z.eqb_spec (s_aout (g_strm g2) - s_aout (g_strm g3)) 0) as [Eq0|Nq0].
  - (* nothing written: done, the input used up *)
    apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
    assert (Hz0 : zlen outb = 0) by lia.
    assert (Hall : used = s_ain (g_strm g2)) by (apply Hroom; lia).
    pose proof (fcost_le_dla FK FK_rng q (s_aout (g_strm g)) flush) as Hfc.
    split; [exact Ho1|]. split; [reflexivity|]. split; [exact Hok3|].
    split; [exact (dl_keep_trans g g2 g3 Hk2 Hk3)|]. split; [lia|].
    split; [change (src_adv (s_src (g_strm g2)) used = src_adv (s_src (g_strm g)) (s_ain (g_strm g)));
            rewrite Es2, Hall, Ea2; reflexivity|].
    split; [|exact Hm1].
    exists d'. split; [exact Ez3|]. split; [exact Hinv'|]. split; [exact Hdb|]. split; [exact Hb0'|].
    split; [exact Hlive|]. split; [exact H01|].
    rewrite Hpend3. rewrite Hall, Ea2 in HE1. lia.
  - (* something written: the next round, with a smaller measure *)
    assert (Hw : 1 <= zlen outb) by lia.
    destruct q.
    { exfalso. rewrite (HQn eq_refl) in Hw. change (zlen (@nil Z)) with 0 in Hw. lia. }
    assert (Hq' : qok (fl13 flush && (zlen outb <? s_aout (g_strm g2))) d' g3 flush).
    { intros Eq. apply andb_true_iff in Eq as [E13 Elt]. apply Z.ltb_lt in Elt.
      split; [exact E13|]. split; [rewrite Ein3, (Hroom Elt); lia|].
      apply HQ; [apply fl13_true; exact E13 | lia]. }
    assert (HE1' : dbud d' + DK * s_ain (g_strm g3) <= dbud d + DK * s_ain (g_strm g) - zlen outb + fcost FK flush)
      by (rewrite Ein3, <- Ea2; nia).
    pose proof (have_cases (s_aout (g_strm g)) (g_size g) (s_aout (g_strm g2)) ltac:(lia) Hao Hhave) as Hhc.
    assert (Hstep : dbud d' + DK * s_ain (g_strm g3)
                    + dla FK (fl13 flush && (zlen outb <? s_aout (g_strm g2))) (s_aout (g_strm g3)) flush + 1
                    <= dbud d + DK * s_ain (g_strm g) + dla FK false (s_aout (g_strm g)) flush
                    /\ zlen outb + 3 * (dbud d' + DK * s_ain (g_strm g3)
                                        + dla FK (fl13 flush && (zlen outb <? s_aout (g_strm g2))) (s_aout (g_strm g3))
                                              flush)
                       <= 3 * (dbud d + DK * s_ain (g_strm g) + dla FK false (s_aout (g_strm g)) flush)).
    { rewrite Ea3. pose proof FK_rng as HFK. unfold dla. unfold fcost in HE1'.
      destruct (fl13 flush).
      - destruct Hhc as [[Esm Hh]|[Esm Hh]]; rewrite Esm; cbn [andb];
          destruct (Z.ltb_spec (zlen outb) (s_aout (g_strm g2))) as [Hlt|Hge]; cbn [andb] in HE1' |- *;
          try (replace (s_aout (g_strm g2) - zlen outb) with 0 by lia; cbn [Z.ltb Z.compare andb]); lia.
      - cbn [andb] in HE1' |- *. lia. }
    destruct Hstep as [Hs1 Hs2].
    eapply mspec_conseq.
    { apply (IH X g3 d' s1 C flush rc (fl13 flush && (zlen outb <? s_aout (g_strm g2))) Hok3 Ez3 Hinv' Hb0').
      - destruct (Z.eq_dec flush Z_FINISH) as [Ef|Ef]; [right; exact Ef|].
        destruct Hlf as [Hl|Hl]; [left; exact (Hlive Ef Hl) | exfalso; exact (Ef Hl)].
      - destruct (dlive d') eqn:Hl; [left; reflexivity|]. right. rewrite Ein3.
        assert (Hu : used = s_ain (g_strm g2)).
        { apply Hfin; [reflexivity|]. destruct Hla as [Hla|Hla]; [left; exact Hla|]. right.
          apply length_zero_iff_nil. pose proof Hav2 as L. unfold zlen in L. lia. }
        lia.
      - exact Hfl.
      - exact Hq'.
      - lia.
      - rewrite (proj1 (proj2 (proj2 (proj2 (proj2 Hk3))))) , Hfd_eq. exact H01.
      - rewrite (proj1 (proj2 (proj2 (proj2 (proj2 Hk3))))), Hfd_eq, Hpend3. lia.
      - exact HW. }
    + intros s mo [-> ->]. split; [reflexivity | exact Ho1].
    + intros r s mo (Ho & Er & Hokr & Hkr & Har & Hsrr & (d'' & Hzr & Hir & Hdbr & Hbr & Hlr & H0r & Hlr2) & Hmr).
      split; [exact Ho|]. split; [exact Er|]. split; [exact Hokr|].
      split; [exact (dl_keep_trans g g3 (fst r) (dl_keep_trans g g2 g3 Hk2 Hk3) Hkr)|]. split; [exact Har|].
      split; [rewrite Hsrr, Ein3;
              change (src_adv (src_adv (s_src (g_strm g2)) used) (s_ain (g_strm g2) - used)
                      = src_adv (s_src (g_strm g)) (s_ain (g_strm g)));
              rewrite src_adv_adv, Es2, Ea2; f_equal; lia|].
      rewrite (proj1 (proj2 (proj2 (proj2 (proj2 Hk3))))), Hfd_eq in H0r, Hlr2, Hmr.
      split; [|exact (wmove_trans _ _ _ _ Hm1 Hmr)].
      exists d''. split; [exact Hzr|]. split; [exact Hir|]. split; [rewrite Hdbr; exact Hdb|]. split; [exact Hbr|].
      split; [intros Ef Hl; apply Hlr; [exact Ef | exact (Hlive Ef Hl)]|].
      split; [exact H0r | exact Hlr2].
Qed.

End Comp.
