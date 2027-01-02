(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dRank —        D4d, the ranking: what one compression call can do to the work left, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    A harness step ends because every call that does not end it lowers a lexicographic rank.  This file is the
    rank's first two parts, over the RT model's code itself (the shape of        's J2M3/M3Room):
    - [rkC]: the work left, 6 * |unread input| + 5 * lookahead + sym_next + 3 * match_available
      + (strstart - block_start).  Reading input, every trip of the four compression loops, and every block flush
      lower it; nothing raises it.
    - [rkT]: the bits produced so far, 8 * |out| + 8 * |pending| + bits held.
    - [RK a b]: from [a] to [b] the work left does not rise, and when it does not fall no bit was produced (and the
      bit count held stays in 0..16).  A block flush with something in it lowers the work left, so the only bits a
      call writes without lowering it are a marker's, a header's, a final block's or a trailer's (the call layer's
      business, in D4dCall). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The rank's parts and the relation *)

Definition rkC (s : DSt) : Z :=
  6 * zlen (zs_in (d_strm s)) + 5 * ls_lookahead (d_ls s) + ts_symnext (d_ts s)
  + 3 * ls_matchavail (d_ls s) + (ls_strstart (d_ls s) - ls_blockstart (d_ls s)).

Definition bwT (b : BW) : Z := 8 * zlen (bw_out b) + bw_valid b.

Definition rkT (s : DSt) : Z := 8 * zlen (zs_out (d_strm s)) + bwT (ts_bw (d_ts s)).

Definition rkV (s : DSt) : Prop := 0 <= bw_valid (ts_bw (d_ts s)) <= 16.

Definition rkI (s : DSt) : Prop :=
  0 <= ts_symnext (d_ts s) /\ 0 <= ls_matchavail (d_ls s) <= 1 /\ ls_blockstart (d_ls s) <= ls_strstart (d_ls s).

Definition RK (a b : DSt) : Prop :=
  rkI a -> rkI b /\ rkC b <= rkC a /\ (rkC b < rkC a \/ (rkT b = rkT a /\ (rkV a -> rkV b))).

Lemma rk_refl : forall s, RK s s.
Proof. intros s H. split; [exact H|]. split; [lia|]. right. split; [reflexivity | intros V; exact V]. Qed.

Lemma rk_trans : forall a b c, RK a b -> RK b c -> RK a c.
Proof.
  intros a b c H1 H2 Ia. destruct (H1 Ia) as (Ib & C1 & D1). destruct (H2 Ib) as (Ic & C2 & D2).
  split; [exact Ic|]. split; [lia|].
  destruct D1 as [L1 | (T1 & V1)]; [left; lia|].
  destruct D2 as [L2 | (T2 & V2)]; [left; lia|].
  right. split; [lia | intros V; exact (V2 (V1 V))].
Qed.

Lemma rk_same : forall a b, (rkI a -> rkI b) -> rkC b = rkC a -> rkT b = rkT a -> (rkV a -> rkV b) -> RK a b.
Proof. intros a b HI HC HT HV Ia. split; [exact (HI Ia)|]. split; [lia|]. right. split; [exact HT | exact HV]. Qed.

Lemma rk_less : forall a b, (rkI a -> rkI b /\ rkC b < rkC a) -> RK a b.
Proof. intros a b H Ia. destruct (H Ia) as (Ib & L). split; [exact Ib|]. split; [lia | left; exact L]. Qed.

(** ** 2. The writer: the drain keeps the bits, the flush of the bit buffer keeps them too *)

Lemma zlen_app_ : forall (a b : list Z), zlen (a ++ b) = zlen a + zlen b.
Proof. intros a b. unfold zlen. rewrite length_app. lia. Qed.

Lemma zlen_nn : forall (a : list Z), 0 <= zlen a.
Proof. intros a. unfold zlen. lia. Qed.

Lemma bwT_flush : forall b, bwT (bw_flush b) = bwT b.
Proof.
  intros [o bf v]. unfold bwT, bw_flush, bw_put_short, bw_put_byte. cbn [bw_out bw_buf bw_valid].
  destruct (Z.eqb_spec v 16) as [E|N]; [cbn [bw_out bw_valid]; rewrite !zlen_app_; unfold zlen; cbn [length]; lia|].
  destruct (Z.leb_spec 8 v) as [L|L]; cbn [bw_out bw_valid]; [rewrite zlen_app_; unfold zlen; cbn [length]; lia|].
  reflexivity.
Qed.

Lemma bw_flush_v : forall b, 0 <= bw_valid b <= 16 -> 0 <= bw_valid (bw_flush b) <= 16.
Proof.
  intros [o bf v] H. cbn [bw_valid] in H. unfold bw_flush. cbn [bw_valid].
  destruct (Z.eqb_spec v 16); [cbn [bw_valid]; lia|].
  destruct (Z.leb_spec 8 v); cbn [bw_valid]; lia.
Qed.

Lemma fp_parts : forall s,
  d_ls (flush_pending s) = d_ls s /\ zs_in (d_strm (flush_pending s)) = zs_in (d_strm s)
  /\ ts_symnext (d_ts (flush_pending s)) = ts_symnext (d_ts s)
  /\ rkT (flush_pending s) = rkT s
  /\ (0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> 0 <= bw_valid (ts_bw (d_ts (flush_pending s))) <= 16).
Proof.
  intros s. unfold flush_pending, rkT, tr_flush_bits. cbv zeta.
  set (b := bw_flush (ts_bw (d_ts s))).
  assert (Eb : bwT b = bwT (ts_bw (d_ts s))) by (unfold b; apply bwT_flush).
  assert (Vb : 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> 0 <= bw_valid b <= 16) by (unfold b; apply bw_flush_v).
  cbn [ts_bw set_bw]. fold b.
  destruct (Z.eqb _ 0).
  - cbn [d_ls d_strm d_ts setD_ts ts_bw set_bw ts_symnext].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Eb; reflexivity | exact Vb].
  - cbn [d_ls d_strm d_ts setD_ts setD_strm ts_bw set_bw ts_symnext zs_in zs_out setZ_out setZ_availout
         setZ_totalout bw_out bw_valid].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|exact Vb].
    unfold bwT in *. cbn [bw_out bw_valid]. rewrite zlen_app_.
    assert (Hl : forall n (l : list Z), zlen (firstn n l) + zlen (skipn n l) = zlen l)
      by (intros n l; unfold zlen; rewrite length_skipn, length_firstn; lia).
    pose proof (Hl (Z.to_nat (if Z.ltb (zs_availout (d_strm s)) (zlen (bw_out b)) then zs_availout (d_strm s)
                               else zlen (bw_out b))) (bw_out b)) as Hs. lia.
Qed.

Lemma rk_fp1 : forall s, RK s (flush_pending s).
Proof.
  intros s. destruct (fp_parts s) as (L & I & S & T & V).
  apply rk_same.
  - unfold rkI. rewrite L, S. intros H; exact H.
  - unfold rkC. rewrite L, I, S. reflexivity.
  - exact T.
  - unfold rkV. exact V.
Qed.

Lemma rk_fp : forall a b, RK a b -> RK a (flush_pending b).
Proof. intros a b H. exact (rk_trans _ _ _ H (rk_fp1 b)). Qed.

(** ** 3. Reading input: [read_buf] and [fill_window] lower the work left by the bytes they read *)

Lemma rb_len : forall w n st, zlen (zs_in (snd (read_buf w n st))) + zlen (fst (read_buf w n st)) = zlen (zs_in st)
  /\ zs_out (snd (read_buf w n st)) = zs_out st.
Proof.
  intros w n st. unfold read_buf. cbv zeta.
  destruct (Z.eqb _ 0); cbn [fst snd zs_in zs_out setZ_totalin setZ_adler setZ_done setZ_in]; [split; [unfold zlen; cbn [length]; lia | reflexivity]|].
  split; [|reflexivity]. unfold zlen. rewrite length_map, length_skipn, length_firstn. lia.
Qed.

(** The window state's part of the work left (the symbol count lives in the trees). *)
Definition lK (l : LSt) (st : ZStrm) : Z :=
  6 * zlen (zs_in st) + 5 * ls_lookahead l + 3 * ls_matchavail l + (ls_strstart l - ls_blockstart l).

Lemma lst_frame_K : forall l l' st, lst_frame l l' -> lK l' st = lK l st
  /\ ls_matchavail l' = ls_matchavail l /\ ls_blockstart l' = ls_blockstart l /\ ls_strstart l' = ls_strstart l.
Proof.
  intros l l' st (_ & Ess & Ela & Ebs & _ & _ & _ & _ & Ema & _). unfold lK. rewrite Ess, Ela, Ebs, Ema.
  repeat split; reflexivity.
Qed.

Lemma slide_hash_parts : forall g l, ls_strstart (slide_hash g l) = ls_strstart l
  /\ ls_lookahead (slide_hash g l) = ls_lookahead l /\ ls_blockstart (slide_hash g l) = ls_blockstart l
  /\ ls_matchavail (slide_hash g l) = ls_matchavail l.
Proof. intros g [] . repeat split; reflexivity. Qed.

Lemma fwp_pre_parts : forall g l, ls_strstart (fst (fwp_pre g l)) - ls_blockstart (fst (fwp_pre g l))
    = ls_strstart l - ls_blockstart l
  /\ ls_lookahead (fst (fwp_pre g l)) = ls_lookahead l /\ ls_matchavail (fst (fwp_pre g l)) = ls_matchavail l.
Proof.
  intros g l. unfold fwp_pre, fwp_slide. cbv zeta.
  destruct (Z.leb _ _); cbn [fst]; [|repeat split; reflexivity].
  match goal with |- context [slide_hash g ?X] => destruct (slide_hash_parts g X) as (A & B & C & D) end.
  rewrite A, B, C, D.
  destruct (Z.ltb _ _); cbn [ls_strstart ls_blockstart ls_lookahead ls_matchavail setL_insert setL_blockstart
                             setL_strstart setL_matchstart setL_window]; repeat split; lia.
Qed.

Lemma fw_step_K : forall g w l st b l' st', fw_step g w l st = (b, l', st') ->
  lK l' st' + (zlen (zs_in st) - zlen (zs_in st')) = lK l st /\ zlen (zs_in st') <= zlen (zs_in st)
  /\ zs_out st' = zs_out st
  /\ ls_matchavail l' = ls_matchavail l
  /\ ls_strstart l' - ls_blockstart l' = ls_strstart l - ls_blockstart l.
Proof.
  intros g w l st b l' st' E. rewrite fw_step_shape in E.
  destruct (fwp_pre_parts g l) as (P1 & P2 & P3).
  destruct (Z.eqb (zlen (zs_in st)) 0).
  - injection E as _ <- <-. unfold lK. rewrite P1, P2, P3. repeat split; lia.
  - injection E as _ <- <-.
    set (r := read_buf w (snd (fwp_pre g l)) st).
    set (l0 := fst (fwp_pre g l)).
    destruct (lst_frame_K _ _ (snd r) (fw_seed_frame g (fwp_blit (fst r) l0))) as (K1 & M1 & B1 & S1).
    destruct (rb_len w (snd (fwp_pre g l)) st) as (R1 & O1). fold r in R1, O1.
    assert (Hb : ls_lookahead (fwp_blit (fst r) l0) = ls_lookahead l0 + zlen (fst r)
                 /\ ls_matchavail (fwp_blit (fst r) l0) = ls_matchavail l0
                 /\ ls_strstart (fwp_blit (fst r) l0) = ls_strstart l0
                 /\ ls_blockstart (fwp_blit (fst r) l0) = ls_blockstart l0)
      by (unfold fwp_blit; cbn [ls_lookahead ls_matchavail ls_strstart ls_blockstart setL_lookahead setL_window];
          repeat split; reflexivity).
    destruct Hb as (B2 & B3 & B4 & B5).
    fold l0 in P1, P2, P3. pose proof (zlen_nn (fst r)) as Z0.
    split; [rewrite K1; unfold lK; rewrite B2, B3, B4, B5; lia|].
    split; [lia|]. split; [exact O1|].
    split; [rewrite M1, B3; exact P3|].
    rewrite S1, B1, B4, B5. exact P1.
Qed.

Lemma fw_loop_K : forall n g w l st,
  lK (fst (fw_loop n g w l st)) (snd (fw_loop n g w l st)) + (zlen (zs_in st) - zlen (zs_in (snd (fw_loop n g w l st))))
    = lK l st
  /\ zlen (zs_in (snd (fw_loop n g w l st))) <= zlen (zs_in st)
  /\ zs_out (snd (fw_loop n g w l st)) = zs_out st
  /\ ls_matchavail (fst (fw_loop n g w l st)) = ls_matchavail l
  /\ ls_strstart (fst (fw_loop n g w l st)) - ls_blockstart (fst (fw_loop n g w l st))
     = ls_strstart l - ls_blockstart l.
Proof.
  induction n as [|n IH]; intros g w l st; cbn [fw_loop];
    [cbn [fst snd]; repeat split; first [lia | reflexivity]|].
  destruct (fw_step g w l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_K _ _ _ _ _ _ _ E) as (K1 & L1 & O1 & M1 & D1).
  destruct b; [cbn [fst snd]; repeat split; first [lia | exact O1]|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [|cbn [fst snd]; repeat split; first [lia | exact O1]].
  destruct (IH g w l1 st1) as (K2 & L2 & O2 & M2 & D2).
  split; [lia|]. split; [lia|]. split; [rewrite O2; exact O1|]. split; lia.
Qed.

Lemma fw_highwater_parts : forall l, ls_strstart (fw_highwater l) = ls_strstart l
  /\ ls_lookahead (fw_highwater l) = ls_lookahead l /\ ls_blockstart (fw_highwater l) = ls_blockstart l
  /\ ls_matchavail (fw_highwater l) = ls_matchavail l.
Proof.
  intros l. unfold fw_highwater. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_highwater setL_window]; repeat split; reflexivity.
Qed.

(** fill: the work left falls by the bytes read; nothing else of the rank moves *)
Lemma fill_parts : forall b s,
  rkC (fill_if b s) + (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm (fill_if b s)))) = rkC s
  /\ zlen (zs_in (d_strm (fill_if b s))) <= zlen (zs_in (d_strm s))
  /\ rkT (fill_if b s) = rkT s /\ d_ts (fill_if b s) = d_ts s
  /\ (rkI s -> rkI (fill_if b s)).
Proof.
  intros b s. unfold fill_if. destruct b; [|split; [lia|]; split; [lia|]; split; [reflexivity|];
                                          split; [reflexivity | intros Hs; exact Hs]].
  unfold fill_window. cbv zeta.
  set (n := (Z.to_nat (zlen (zs_in (d_strm s))) + 2)%nat).
  destruct (fw_loop_K n (d_cfg s) (d_wrap s) (d_ls s) (d_strm s)) as (K & L & O & M & D).
  set (r := fw_loop n (d_cfg s) (d_wrap s) (d_ls s) (d_strm s)) in *.
  destruct (fw_highwater_parts (fst r)) as (H1 & H2 & H3 & H4).
  unfold rkC, rkT, rkI, lK in *. cbn [d_ls d_strm d_ts setD_ls setD_strm fst snd].
  rewrite H1, H2, H3, H4. rewrite O.
  split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  intros (I1 & I2 & I3). split; [exact I1|]. split; lia.
Qed.

(** ** 4. The tallies, the hash, the block flush *)

Lemma tally_lit_parts : forall c se ts, ts_symnext (snd (tr_tally_lit c se ts)) = ts_symnext ts + 3
  /\ ts_bw (snd (tr_tally_lit c se ts)) = ts_bw ts
  /\ (fst (tr_tally_lit c se ts) = true -> ts_symnext (snd (tr_tally_lit c se ts)) = se).
Proof.
  intros c se ts. unfold tr_tally_lit. cbv zeta. cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|]. intros E. apply Z.eqb_eq in E. exact E.
Qed.

Lemma tally_dist_parts : forall d n se ts, ts_symnext (snd (tr_tally_dist d n se ts)) = ts_symnext ts + 3
  /\ ts_bw (snd (tr_tally_dist d n se ts)) = ts_bw ts.
Proof.
  intros d n se ts. unfold tr_tally_dist. cbv zeta. cbn [fst snd].
  split; reflexivity.
Qed.

Lemma insert_string_parts : forall g str l, ls_strstart (snd (insert_string g str l)) = ls_strstart l
  /\ ls_lookahead (snd (insert_string g str l)) = ls_lookahead l
  /\ ls_blockstart (snd (insert_string g str l)) = ls_blockstart l
  /\ ls_matchavail (snd (insert_string g str l)) = ls_matchavail l.
Proof. intros g str l. unfold insert_string. cbv zeta. cbn [snd]. repeat split; reflexivity. Qed.

(** The block flush: the work left drops by the symbols and the span flushed. *)
Lemma fbo_parts : forall k s,
  rkC (flush_block_only k s) = rkC s - ts_symnext (d_ts s) - (ls_strstart (d_ls s) - ls_blockstart (d_ls s))
  /\ (rkI s -> rkI (flush_block_only k s)).
Proof.
  intros k s. unfold flush_block_only. cbv zeta.
  match goal with |- context [flush_pending ?X] => set (u := X) end.
  destruct (fp_parts u) as (L & I & S & _).
  assert (Su : ts_symnext (d_ts u) = 0)
    by (unfold u; cbn [d_ts setD_ls setD_ts]; apply tr_flush_block_post).
  assert (Lu : d_ls u = setL_blockstart (ls_strstart (d_ls s)) (d_ls s)) by reflexivity.
  assert (Iu : zs_in (d_strm u) = zs_in (d_strm s)) by reflexivity.
  unfold rkC, rkI. rewrite L, I, S, Su, Lu, Iu.
  cbn [ls_lookahead ls_matchavail ls_strstart ls_blockstart setL_blockstart].
  split; [lia|]. intros (_ & M & _). repeat split; lia.
Qed.

Lemma rk_fbo_strict : forall k s, (rkI s -> 0 < ts_symnext (d_ts s)) -> RK s (flush_block_only k s).
Proof.
  intros k s Hp. apply rk_less. intros Is. destruct (fbo_parts k s) as (C & I).
  split; [exact (I Is)|]. pose proof (Hp Is). destruct Is as (_ & _ & B). lia.
Qed.

Lemma fb_parts : forall k x o s, flush_block k x = (o, s) -> s = flush_block_only k x
  /\ (o = Some (if Z.eqb k 0 then NeedMore else FinishStarted) \/ o = None).
Proof.
  intros k x o s E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only k x))) 0); injection E as <- <-;
    split; [reflexivity | left; reflexivity | reflexivity | right; reflexivity].
Qed.

(** ** 5. The insert loops move strstart by exactly their count *)

Lemma ds_insert_parts : forall n f g mi l, ls_prevlen l = Z.of_nat (S n) -> (n < f)%nat ->
  ls_strstart (ds_insert f g mi l) = ls_strstart l + Z.of_nat (S n)
  /\ ls_lookahead (ds_insert f g mi l) = ls_lookahead l
  /\ ls_blockstart (ds_insert f g mi l) = ls_blockstart l
  /\ ls_matchavail (ds_insert f g mi l) = ls_matchavail l.
Proof.
  induction n as [|n IH]; intros f g mi l Hp Hf; (destruct f as [|f]; [lia|]); cbn [ds_insert]; cbv zeta.
  - set (l1 := setL_strstart (ls_strstart l + 1) l).
    assert (E2 : ls_strstart (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_strstart l1
               /\ ls_lookahead (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_lookahead l1
               /\ ls_blockstart (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_blockstart l1
               /\ ls_matchavail (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_matchavail l1
               /\ ls_prevlen (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_prevlen l1)
      by (destruct (Z.leb _ _); [unfold insert_string; cbv zeta; cbn [snd]; repeat split; reflexivity
                                | repeat split; reflexivity]).
    set (l2 := if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1) in *.
    destruct E2 as (A1 & A2 & A3 & A4 & A5).
    replace (Z.eqb (ls_prevlen (setL_prevlen (ls_prevlen l2 - 1) l2)) 0) with true
      by (cbn [ls_prevlen setL_prevlen]; rewrite A5; unfold l1; cbn [ls_prevlen setL_strstart]; rewrite Hp;
          cbn; reflexivity).
    cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_prevlen].
    rewrite A1, A2, A3, A4. unfold l1. cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_strstart].
    repeat split; lia.
  - set (l1 := setL_strstart (ls_strstart l + 1) l).
    assert (E2 : ls_strstart (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_strstart l1
               /\ ls_lookahead (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_lookahead l1
               /\ ls_blockstart (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_blockstart l1
               /\ ls_matchavail (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_matchavail l1
               /\ ls_prevlen (if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1)
                 = ls_prevlen l1)
      by (destruct (Z.leb _ _); [unfold insert_string; cbv zeta; cbn [snd]; repeat split; reflexivity
                                | repeat split; reflexivity]).
    set (l2 := if Z.leb (ls_strstart l1) mi then snd (insert_string g (ls_strstart l1) l1) else l1) in *.
    destruct E2 as (A1 & A2 & A3 & A4 & A5).
    assert (Hp3 : ls_prevlen (setL_prevlen (ls_prevlen l2 - 1) l2) = Z.of_nat (S n)).
    { cbn [ls_prevlen setL_prevlen]. rewrite A5. unfold l1. cbn [ls_prevlen setL_strstart]. rewrite Hp. lia. }
    replace (Z.eqb (ls_prevlen (setL_prevlen (ls_prevlen l2 - 1) l2)) 0) with false
      by (rewrite Hp3; symmetry; apply Z.eqb_neq; lia).
    destruct (IH f g mi _ Hp3 ltac:(lia)) as (B1 & B2 & B3 & B4).
    rewrite B1, B2, B3, B4. cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_prevlen].
    rewrite A1, A2, A3, A4. unfold l1. cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_strstart].
    repeat split; lia.
Qed.

Lemma df_insert_parts : forall k f g n l, n = Z.of_nat (S k) -> (k < f)%nat ->
  ls_strstart (df_insert f g n l) = ls_strstart l + n
  /\ ls_lookahead (df_insert f g n l) = ls_lookahead l
  /\ ls_blockstart (df_insert f g n l) = ls_blockstart l
  /\ ls_matchavail (df_insert f g n l) = ls_matchavail l.
Proof.
  induction k as [|k IH]; intros f g n l Hn Hf; (destruct f as [|f]; [lia|]); cbn [df_insert]; cbv zeta.
  - replace (Z.eqb (n - 1) 0) with true by (symmetry; apply Z.eqb_eq; lia).
    destruct (insert_string_parts g (ls_strstart (setL_strstart (ls_strstart l + 1) l))
                (setL_strstart (ls_strstart l + 1) l)) as (A1 & A2 & A3 & A4).
    rewrite A1, A2, A3, A4. cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_strstart].
    repeat split; lia.
  - replace (Z.eqb (n - 1) 0) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH f g (n - 1) (snd (insert_string g (ls_strstart (setL_strstart (ls_strstart l + 1) l))
                                    (setL_strstart (ls_strstart l + 1) l))) ltac:(lia) ltac:(lia))
      as (B1 & B2 & B3 & B4).
    rewrite B1, B2, B3, B4.
    destruct (insert_string_parts g (ls_strstart (setL_strstart (ls_strstart l + 1) l))
                (setL_strstart (ls_strstart l + 1) l)) as (A1 & A2 & A3 & A4).
    rewrite A1, A2, A3, A4. cbn [ls_strstart ls_lookahead ls_blockstart ls_matchavail setL_strstart].
    repeat split; lia.
Qed.

(** ** 6. One trip of the four loops *)

Definition StepRK (a : DSt) (r : DsStep) : Prop :=
  match r with DsCont s => RK a s | DsRet _ s => RK a s | DsBreak s => RK a s end.

Lemma steprk_trans : forall a b r, RK a b -> StepRK b r -> StepRK a r.
Proof. intros a b r H1 H2. destruct r; exact (rk_trans _ _ _ H1 H2). Qed.

(** the fields the rank reads, of a window state *)
Definition KV (l l' : LSt) : Prop :=
  ls_strstart l' = ls_strstart l /\ ls_lookahead l' = ls_lookahead l /\ ls_blockstart l' = ls_blockstart l
  /\ ls_matchavail l' = ls_matchavail l.

Lemma rkC_setls : forall l s, rkC (setD_ls l s) = 6 * zlen (zs_in (d_strm s)) + 5 * ls_lookahead l
  + ts_symnext (d_ts s) + 3 * ls_matchavail l + (ls_strstart l - ls_blockstart l).
Proof. intros l s. reflexivity. Qed.

(** The flush after a tally (sym_next at least 3 there): the work left falls further; any bits. *)
Lemma rk_after_tally_flush : forall a s3 k o s4, flush_block k s3 = (o, s4) ->
  (rkI a -> rkI s3 /\ rkC s3 < rkC a /\ 3 <= ts_symnext (d_ts s3)) -> RK a s4.
Proof.
  intros a s3 k o s4 E H. destruct (fb_parts _ _ _ _ E) as (-> & _).
  apply rk_less. intros Ia. destruct (H Ia) as (I3 & L3 & S3).
  destruct (fbo_parts k s3) as (C & I). split; [exact (I I3)|].
  destruct I3 as (_ & _ & B). lia.
Qed.
