(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFill1 — group M: pair D17b, [fill_window]'s pieces.

    One trip of [fill_window]'s loop is, in both models: a window slide when
    [strstart] has reached [w_size + MAX_DIST] ([s5_pre] / [rt_pre]), a stop
    when there is no input, a [read_buf] into the window after the
    lookahead ([MReadBuf]), the lookahead bump, and the hash re-seed over
    the [insert] pending strings ([s5_seed] / [RtDeflate14.fw_seed]).  This file
    proves each piece on [lz_rel]; [MFill2] assembles the trip and the loop.

    - [m_fw_insert]: S5's [fill_window_insert] (fuel exactly [insert]) is
      RT's [fw_insert] (fuel [insert + 1], stops at [insert = 0]).
    - [m_seed]: the re-seed.
    - [m_slide]: the slide (window move, [match_start] mod 2^32,
      [strstart] / [block_start] down by [w_size], [insert] clamp,
      [slide_hash]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Ltac lz_destr H :=
  unfold lz_rel in H; cbv zeta in H;
  destruct H as (Hlw & Hlp & Hlh & Hrw & Hrp & Hrh & Hwsz & Hih & Hbs & Hml & Hpm & Hma & Hss & Hms
                 & Hla & Hpl & Hin & Hhw).

Ltac rt_ls :=
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setD_strm RtDeflate14.setL_window RtDeflate14.setL_prev
    RtDeflate14.setL_head RtDeflate14.setL_insh
       RtDeflate14.setL_blockstart RtDeflate14.setL_matchlen RtDeflate14.setL_prevmatch RtDeflate14.setL_matchavail
         RtDeflate14.setL_strstart
       RtDeflate14.setL_matchstart RtDeflate14.setL_lookahead RtDeflate14.setL_prevlen RtDeflate14.setL_insert
         RtDeflate14.setL_highwater
       RtDeflate14.setL_windowsize
       RtDeflate14.ls_window RtDeflate14.ls_prev RtDeflate14.ls_head RtDeflate14.ls_insh RtDeflate14.ls_blockstart
         RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch
       RtDeflate14.ls_matchavail RtDeflate14.ls_strstart RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead
         RtDeflate14.ls_prevlen RtDeflate14.ls_insert
       RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].

(* ------------------------------------------------------------------------- *)
(* 1.  The insert loop                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma m_s5_fwi_S : forall f s str,
  ubsan_halts.Z.DeflateLz.fill_window_insert (S f) s str
  = if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_insert s) 0) then
      let s1 := ubsan_halts.Z.DeflateState.set_insert (fst (ubsan_halts.Z.DeflateLz.insert_string s str))
        (ubsan_halts.Z.DeflateState.ds_insert s - 1) in
      if Z.ltb (ubsan_halts.Z.DeflateState.ds_lookahead s1 + ubsan_halts.Z.DeflateState.ds_insert s1)
        ubsan_halts.Z.DeflateState.MIN_MATCH then s1
      else ubsan_halts.Z.DeflateLz.fill_window_insert f s1 (str + 1)
    else s.
Proof. reflexivity. Qed.

Lemma m_rt_fwi_S : forall f g str l,
  RtDeflate14.fw_insert (S f) g str l
  = if Z.eqb (RtDeflate14.ls_insert l) 0 then l
    else
      let l4 := RtDeflate14.setL_insert (RtDeflate14.ls_insert l - 1) (snd (RtDeflate14.insert_string g str l)) in
      if Z.ltb (RtDeflate14.ls_lookahead l4 + RtDeflate14.ls_insert l4) Chunk.MIN_MATCH then l4
      else RtDeflate14.fw_insert f g (str + 1) l4.
Proof. reflexivity. Qed.

(** The RT fields the insert loop leaves alone. *)
Definition ins_frame (l l' : RtDeflate14.LSt) : Prop :=
  RtDeflate14.ls_window l' = RtDeflate14.ls_window l /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l
  /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l /\ RtDeflate14.ls_prevmatch l' = RtDeflate14.ls_prevmatch l
  /\ RtDeflate14.ls_matchavail l' = RtDeflate14.ls_matchavail l /\ RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart
    l
  /\ RtDeflate14.ls_matchstart l' = RtDeflate14.ls_matchstart l /\ RtDeflate14.ls_lookahead l' =
    RtDeflate14.ls_lookahead l
  /\ RtDeflate14.ls_prevlen l' = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_highwater l' = RtDeflate14.ls_highwater l
  /\ RtDeflate14.ls_windowsize l' = RtDeflate14.ls_windowsize l
  /\ 0 <= RtDeflate14.ls_insert l' <= RtDeflate14.ls_insert l.

Lemma m_set_insert_lz : forall s t v,
  lz_rel s t -> lz_rel (ubsan_halts.Z.DeflateState.set_insert s v) (RtDeflate14.setD_ls (RtDeflate14.setL_insert v
    (RtDeflate14.d_ls t)) t).
Proof.
  intros s t v H. lz_destr H. unfold lz_rel. cbv zeta. autorewrite with s5f_insert. rt_ls.
  repeat split; assumption.
Qed.

Theorem m_fw_insert_g : forall gw gm n m s t str,
  lz_rel s t -> s5_geom_g gw gm s -> cfg_facts_g gw gm (RtDeflate14.d_cfg t) -> RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t) = (2 * 2 ^ gw) ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= (2 * 2 ^ gw) ->
  (RtDeflate14.ls_insert (RtDeflate14.d_ls t) = 0 \/ 3 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) +
    RtDeflate14.ls_insert (RtDeflate14.d_ls t)) ->
  RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Z.of_nat n -> RtDeflate14.ls_insert (RtDeflate14.d_ls t) < Z.of_nat m ->
  str = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_insert (RtDeflate14.d_ls t) ->
  lz_rel (ubsan_halts.Z.DeflateLz.fill_window_insert n s str)
         (RtDeflate14.setD_ls (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) str (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (ubsan_halts.Z.DeflateLz.fill_window_insert n s str) = nonlz_view s
  /\ ins_frame (RtDeflate14.d_ls t) (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) str (RtDeflate14.d_ls t)).
Proof.
  induction n as [|n IH]; intros m s t str Hl Hg Hc Hws Hins Hroom Hgo Hn Hm Hstr.
  - (* insert is 0: both stop *)
    assert (Hi0 : RtDeflate14.ls_insert (RtDeflate14.d_ls t) = 0) by lia.
    destruct m as [|m]; [lia|]. rewrite m_rt_fwi_S. rewrite Hi0. cbn [Z.eqb].
    cbn [ubsan_halts.Z.DeflateLz.fill_window_insert].
    replace (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t) with t by (destruct t; reflexivity).
    split; [exact Hl|]. split; [reflexivity|].
    unfold ins_frame. rewrite Hi0. repeat split; lia.
  - destruct m as [|m]; [lia|]. rewrite m_s5_fwi_S, m_rt_fwi_S.
    assert (Hii : ubsan_halts.Z.DeflateState.ds_insert s = RtDeflate14.ls_insert (RtDeflate14.d_ls t))
      by (pose proof Hl as H'; lz_destr H'; exact Hin).
    rewrite Hii.
    destruct (Z.eqb_spec (RtDeflate14.ls_insert (RtDeflate14.d_ls t)) 0) as [E|E]; cbn [negb].
    + replace (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t) with t by (destruct t; reflexivity).
      split; [exact Hl|]. split; [reflexivity|].
      unfold ins_frame. repeat split; lia.
    + destruct Hgo as [Hgo|Hgo]; [contradiction|].
      destruct ((m_insert_string_g gw gm) s t str Hl Hg Hc Hws ltac:(lia) ltac:(lia)) as (_ & Hl1 & Hv1).
      cbv zeta.
      set (s1 := ubsan_halts.Z.DeflateState.set_insert (fst (ubsan_halts.Z.DeflateLz.insert_string s str))
        (RtDeflate14.ls_insert (RtDeflate14.d_ls t) - 1)).
      set (l1 := RtDeflate14.setL_insert (RtDeflate14.ls_insert (RtDeflate14.d_ls t) - 1)
                   (snd (RtDeflate14.insert_string (RtDeflate14.d_cfg t) str (RtDeflate14.d_ls t)))).
      assert (Hl2 : lz_rel s1 (RtDeflate14.setD_ls l1 t)).
      { pose proof (m_set_insert_lz _ _ (RtDeflate14.ls_insert (RtDeflate14.d_ls t) - 1) Hl1) as H.
        exact H. }
      assert (Hv2 : nonlz_view s1 = nonlz_view s) by (exact Hv1).
      (* the two models' stop tests agree *)
      assert (Hla1 : ubsan_halts.Z.DeflateState.ds_lookahead s1 = RtDeflate14.ls_lookahead l1)
        by (pose proof Hl2 as H'; lz_destr H'; exact Hla).
      assert (Hin1 : ubsan_halts.Z.DeflateState.ds_insert s1 = RtDeflate14.ls_insert l1)
        by (pose proof Hl2 as H'; lz_destr H'; exact Hin).
      rewrite Hla1, Hin1. unfold ubsan_halts.Z.DeflateState.MIN_MATCH. change Chunk.MIN_MATCH with 3.
      (* RT facts of l1 *)
      assert (Hf1 : RtDeflate14.ls_insert l1 = RtDeflate14.ls_insert (RtDeflate14.d_ls t) - 1
                    /\ RtDeflate14.ls_lookahead l1 = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
                    /\ RtDeflate14.ls_strstart l1 = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
                    /\ RtDeflate14.ls_windowsize l1 = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
                    /\ ins_frame (RtDeflate14.d_ls t) l1).
      { subst l1. unfold RtDeflate14.insert_string. cbv zeta. cbn [snd]. rt_ls.
        unfold ins_frame. rt_ls. repeat split; lia. }
      destruct Hf1 as (Hi1 & Hla1' & Hss1 & Hws1 & Hfr1).
      destruct (Z.ltb_spec (RtDeflate14.ls_lookahead l1 + RtDeflate14.ls_insert l1) 3) as [Lt|Ge].
      * split; [exact Hl2|]. split; [exact Hv2|]. exact Hfr1.
      * assert (Hs5g : s5_geom_g gw gm s1) by (destruct Hg; constructor; assumption).
        assert (P1 : cfg_facts_g gw gm (RtDeflate14.d_cfg (RtDeflate14.setD_ls l1 t))) by exact Hc.
        assert (P2 : RtDeflate14.ls_windowsize (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) = (2 * 2 ^ gw))
          by (cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P3 : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) <= RtDeflate14.ls_strstart
          (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)))
          by (cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P4 : RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) + RtDeflate14.ls_lookahead
          (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) <= (2 * 2 ^ gw))
          by (cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P5 : RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) = 0
                     \/ 3 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) +
                       RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)))
          by (cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P6 : RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) <= Z.of_nat n) by (cbn
          [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P7 : RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) < Z.of_nat m) by (cbn
          [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        assert (P8 : str + 1 = RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)) -
          RtDeflate14.ls_insert (RtDeflate14.d_ls (RtDeflate14.setD_ls l1 t)))
          by (cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; lia).
        destruct (IH m s1 (RtDeflate14.setD_ls l1 t) (str + 1) Hl2 Hs5g P1 P2 P3 P4 P5 P6 P7 P8) as (IH1 & IH2 & IH3).
        cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls] in IH1, IH2, IH3.
        replace (RtDeflate14.setD_ls (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) (str + 1) l1) (RtDeflate14.setD_ls
          l1 t))
          with (RtDeflate14.setD_ls (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) (str + 1) l1) t) in IH1
          by (destruct t; reflexivity).
        split; [exact IH1|]. split; [rewrite IH2; exact Hv2|].
        destruct Hfr1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
        destruct IH3 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
        unfold ins_frame. repeat split; congruence || lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption) ].

Theorem m_fw_insert : forall n m s t str,
  lz_rel s t -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg t) -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536
    ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= 65536 ->
  (RtDeflate14.ls_insert (RtDeflate14.d_ls t) = 0 \/ 3 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) +
    RtDeflate14.ls_insert (RtDeflate14.d_ls t)) ->
  RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Z.of_nat n -> RtDeflate14.ls_insert (RtDeflate14.d_ls t) < Z.of_nat m ->
  str = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_insert (RtDeflate14.d_ls t) ->
  lz_rel (ubsan_halts.Z.DeflateLz.fill_window_insert n s str)
         (RtDeflate14.setD_ls (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) str (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (ubsan_halts.Z.DeflateLz.fill_window_insert n s str) = nonlz_view s
  /\ ins_frame (RtDeflate14.d_ls t) (RtDeflate14.fw_insert m (RtDeflate14.d_cfg t) str (RtDeflate14.d_ls t)).
Proof. intros. eapply (m_fw_insert_g 15 8); via_g_close. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The re-seed                                                           *)
(* ------------------------------------------------------------------------- *)

Definition s5_seed (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_lookahead s +
    ubsan_halts.Z.DeflateState.ds_insert s) then
    let str := ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_insert s in
    let s := ubsan_halts.Z.DeflateState.set_ins_h s (arr_get (ubsan_halts.Z.DeflateState.ds_window s) str) in
    let s := ubsan_halts.Z.DeflateState.set_ins_h s (ubsan_halts.Z.DeflateLz.update_hash s
      (ubsan_halts.Z.DeflateState.ds_ins_h s) (arr_get (ubsan_halts.Z.DeflateState.ds_window s) (str + 1))) in
    ubsan_halts.Z.DeflateLz.fill_window_insert (Z.to_nat (ubsan_halts.Z.DeflateState.ds_insert s)) s str
  else s.

Lemma m_set_ins_h_lz : forall s t v,
  lz_rel s t -> lz_rel (ubsan_halts.Z.DeflateState.set_ins_h s v) (RtDeflate14.setD_ls (RtDeflate14.setL_insh v
    (RtDeflate14.d_ls t)) t).
Proof.
  intros s t v H. lz_destr H. unfold lz_rel. cbv zeta. autorewrite with s5f_ins_h. rt_ls.
  repeat split; assumption.
Qed.

Theorem m_seed_g : forall gw gm s t,
  lz_rel s t -> s5_geom_g gw gm s -> cfg_facts_g gw gm (RtDeflate14.d_cfg t) -> RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t) = (2 * 2 ^ gw) ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= (2 * 2 ^ gw) ->
  lz_rel (s5_seed s) (RtDeflate14.setD_ls (RtDeflate14.fw_seed (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (s5_seed s) = nonlz_view s
  /\ ins_frame (RtDeflate14.d_ls t) (RtDeflate14.fw_seed (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)).
Proof.
  intros gw gm s t Hl Hg Hc Hws Hins Hla0 Hroom.
  pose proof Hl as H'. lz_destr H'.
  unfold s5_seed, RtDeflate14.fw_seed. rewrite Hla, Hin. unfold ubsan_halts.Z.DeflateState.MIN_MATCH. change
    Chunk.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) + RtDeflate14.ls_insert (RtDeflate14.d_ls t)))
    as [Go|No].
  - cbv zeta. rewrite ?Hss, ?Hin.
    set (str := RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_insert (RtDeflate14.d_ls t)).
    assert (Hw0 : arr_get (ubsan_halts.Z.DeflateState.ds_window s) str = RtDeflate14.ls_window (RtDeflate14.d_ls t) str)
      by (apply Hrw; lia).
    assert (Hw1 : arr_get (ubsan_halts.Z.DeflateState.ds_window s) (str + 1) = RtDeflate14.ls_window (RtDeflate14.d_ls
      t) (str + 1))
      by (apply Hrw; lia).
    autorewrite with s5f_ins_h. rewrite ?Hin, ?Hw0, ?Hw1.
    destruct Hg as [G0 G1 G2 G3 G4 G5 G6 G7].
    rewrite (m_update_hash_g (gm + 7) _ (RtDeflate14.d_cfg t))
      by (first [ unfold geom_ok in G0; lia | autorewrite with s5f_ins_h; destruct Hc; congruence ]).
    set (h1 := RtDeflate14.update_hash (RtDeflate14.d_cfg t) (RtDeflate14.ls_window (RtDeflate14.d_ls t) str)
      (RtDeflate14.ls_window (RtDeflate14.d_ls t) (str + 1))).
    set (s2 := ubsan_halts.Z.DeflateState.set_ins_h (ubsan_halts.Z.DeflateState.set_ins_h s (RtDeflate14.ls_window
      (RtDeflate14.d_ls t) str)) h1).
    set (t2 := RtDeflate14.setD_ls (RtDeflate14.setL_insh h1 (RtDeflate14.d_ls t)) t).
    assert (Hl2 : lz_rel s2 t2).
    { pose proof (m_set_ins_h_lz s t (RtDeflate14.ls_window (RtDeflate14.d_ls t) str) Hl) as H1.
      pose proof (m_set_ins_h_lz _ _ h1 H1) as H2. exact H2. }
    assert (Hs2g : s5_geom_g gw gm s2) by (constructor; assumption).
    assert (P1 : cfg_facts_g gw gm (RtDeflate14.d_cfg t2)) by exact Hc.
    assert (P2 : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t2) = (2 * 2 ^ gw)) by exact Hws.
    assert (P3 : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t2) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t2)) by
      exact Hins.
    assert (P4 : RtDeflate14.ls_strstart (RtDeflate14.d_ls t2) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t2) <= (2 *
      2 ^ gw)) by exact Hroom.
    assert (P5 : RtDeflate14.ls_insert (RtDeflate14.d_ls t2) = 0 \/ 3 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t2)
      + RtDeflate14.ls_insert (RtDeflate14.d_ls t2))
      by (right; exact Go).
    assert (P6 : RtDeflate14.ls_insert (RtDeflate14.d_ls t2) <= Z.of_nat (Z.to_nat (RtDeflate14.ls_insert
      (RtDeflate14.d_ls t)))) by (cbn; lia).
    assert (P7 : RtDeflate14.ls_insert (RtDeflate14.d_ls t2) < Z.of_nat (Z.to_nat (RtDeflate14.ls_insert
      (RtDeflate14.d_ls t)) + 1)) by (cbn; lia).
    assert (P8 : str = RtDeflate14.ls_strstart (RtDeflate14.d_ls t2) - RtDeflate14.ls_insert (RtDeflate14.d_ls t2)) by
      reflexivity.
    destruct ((m_fw_insert_g gw gm) _ _ s2 t2 str Hl2 Hs2g P1 P2 P3 P4 P5 P6 P7 P8) as (R1 & R2 & R3).
    subst t2. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls] in R1, R2, R3.
    replace (RtDeflate14.setD_ls (RtDeflate14.fw_insert (Z.to_nat (RtDeflate14.ls_insert (RtDeflate14.d_ls t)) + 1)
      (RtDeflate14.d_cfg t) str
                           (RtDeflate14.setL_insh h1 (RtDeflate14.d_ls t))) (RtDeflate14.setD_ls (RtDeflate14.setL_insh
                             h1 (RtDeflate14.d_ls t)) t))
      with (RtDeflate14.setD_ls (RtDeflate14.fw_insert (Z.to_nat (RtDeflate14.ls_insert (RtDeflate14.d_ls t)) + 1)
        (RtDeflate14.d_cfg t) str
                           (RtDeflate14.setL_insh h1 (RtDeflate14.d_ls t))) t) in R1 by (destruct t; reflexivity).
    assert (Hi2 : ubsan_halts.Z.DeflateState.ds_insert s2 = RtDeflate14.ls_insert (RtDeflate14.d_ls t)) by exact Hin.
    try fold s2. rewrite ?Hi2.
    split; [exact R1|]. split; [rewrite R2; reflexivity|].
    destruct R3 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    cbn [RtDeflate14.setL_insh RtDeflate14.ls_window RtDeflate14.ls_blockstart RtDeflate14.ls_matchlen
      RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail
         RtDeflate14.ls_strstart RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead RtDeflate14.ls_prevlen
           RtDeflate14.ls_highwater RtDeflate14.ls_windowsize
         RtDeflate14.ls_insert] in *.
    unfold ins_frame. repeat split; congruence || lia.
  - replace (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t) with t by (destruct t; reflexivity).
    split; [exact Hl|]. split; [reflexivity|]. unfold ins_frame. repeat split; lia.
Qed.
Theorem m_seed : forall s t,
  lz_rel s t -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg t) -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536
    ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= 65536 ->
  lz_rel (s5_seed s) (RtDeflate14.setD_ls (RtDeflate14.fw_seed (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (s5_seed s) = nonlz_view s
  /\ ins_frame (RtDeflate14.d_ls t) (RtDeflate14.fw_seed (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)).
Proof. intros. eapply (m_seed_g 15 8); via_g_close. Qed.
