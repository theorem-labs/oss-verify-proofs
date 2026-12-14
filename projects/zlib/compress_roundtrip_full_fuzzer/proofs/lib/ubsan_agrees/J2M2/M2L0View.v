(** * J2M2.M2L0View — the level-0 walk invariant: [DsInv] at [l0_view], through level 0's window moves
      (pc-inflate,           , J2-M2 level 0)

    - §1 [unpark] (deflateParams' repair of a parked hash) touches only [head] and [prev];
    - §2 the view at level 0, and its projections;
    - §3 the chain clause at the view: an append above [strstart] with a [strstart] advance ([window_ext_inv],
      [flr_advance]), a parked slide ([slide_hash_inv]), a cleared hash (no inserted position);
    - §4 [DsInv] at the view rebuilt from its moving parts (WinInv, CkInv, the chain clause) and the parts level 0
      never moves ([ts_same]: trees, symbol buffer, frequencies; matchavail, matchlen, prevlen).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
  Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwPend plain_halts.DfArm plain_halts.ZRTreeState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M3.M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require Import M2L0Session.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       fst snd] in *.

(* ========================================================================== *)
(** ** 1. unpark touches only head and prev                                   *)
(* ========================================================================== *)

Local Ltac unpark_cases :=
  unfold unpark, slide_hash, clear_hash; cbv zeta;
  destruct (Z.eqb _ 0); [reflexivity|]; destruct (Z.eqb _ 1); reflexivity.

Lemma unpark_window : forall g k l, ls_window (unpark g k l) = ls_window l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_strstart : forall g k l, ls_strstart (unpark g k l) = ls_strstart l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_lookahead : forall g k l, ls_lookahead (unpark g k l) = ls_lookahead l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_insert : forall g k l, ls_insert (unpark g k l) = ls_insert l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_blockstart : forall g k l, ls_blockstart (unpark g k l) = ls_blockstart l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_windowsize : forall g k l, ls_windowsize (unpark g k l) = ls_windowsize l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_matchavail : forall g k l, ls_matchavail (unpark g k l) = ls_matchavail l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_matchlen : forall g k l, ls_matchlen (unpark g k l) = ls_matchlen l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_prevlen : forall g k l, ls_prevlen (unpark g k l) = ls_prevlen l.
Proof. intros g k l. unpark_cases. Qed.
Lemma unpark_matchstart : forall g k l, ls_matchstart (unpark g k l) = ls_matchstart l.
Proof. intros g k l. unpark_cases. Qed.

Local Ltac unpark_set :=
  unfold unpark, slide_hash, clear_hash; cbv zeta;
  destruct (Z.eqb _ 0); [reflexivity|]; destruct (Z.eqb _ 1); reflexivity.

Lemma unpark_set_insert : forall g k v l, unpark g k (setL_insert v l) = setL_insert v (unpark g k l).
Proof. intros g k v l. unpark_set. Qed.
Lemma unpark_set_blockstart : forall g k v l, unpark g k (setL_blockstart v l) = setL_blockstart v (unpark g k l).
Proof. intros g k v l. unpark_set. Qed.
Lemma unpark_set_strstart : forall g k v l, unpark g k (setL_strstart v l) = setL_strstart v (unpark g k l).
Proof. intros g k v l. unpark_set. Qed.
Lemma unpark_set_window : forall g k v l, unpark g k (setL_window v l) = setL_window v (unpark g k l).
Proof. intros g k v l. unpark_set. Qed.
Lemma unpark_set_highwater : forall g k v l, unpark g k (setL_highwater v l) = setL_highwater v (unpark g k l).
Proof. intros g k v l. unpark_set. Qed.

Lemma unpark_ge2 : forall g k l, k <> 0 -> k <> 1 -> unpark g k l = clear_hash g l.
Proof.
  intros g k l H0 H1. unfold unpark.
  destruct (Z.eqb_spec k 0) as [E|_]; [contradiction|].
  destruct (Z.eqb_spec k 1) as [E|_]; [contradiction|]. reflexivity.
Qed.

Lemma unpark_0 : forall g l, unpark g 0 l = l.
Proof. reflexivity. Qed.

Lemma unpark_1 : forall g l, unpark g 1 l = slide_hash g l.
Proof. reflexivity. Qed.

(** An empty head stays empty under the repair. *)
Lemma head_nil_unpark : forall g k l, 0 < dg_w_size g ->
  (forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL) ->
  forall h, 0 <= h < dg_hash_size g -> ls_head (unpark g k l) h = NIL.
Proof.
  intros g k l Hw Hn h Hh.
  assert (Hr : (0 <=? h) && (h <? dg_hash_size g) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold unpark.
  destruct (Z.eqb k 0); [exact (Hn h Hh)|].
  destruct (Z.eqb k 1).
  - unfold slide_hash, slide_range. cbv zeta. lsimp. rewrite Hr, (Hn h Hh).
    unfold slide_one, NIL. destruct (Z.leb_spec (dg_w_size g) 0) as [E|_]; [lia|]. reflexivity.
  - unfold clear_hash. lsimp. rewrite Hr. reflexivity.
Qed.

Lemma clear_head_nil : forall g l h, 0 <= h < dg_hash_size g -> ls_head (clear_hash g l) h = NIL.
Proof.
  intros g l h Hh. unfold clear_hash. lsimp.
  replace ((0 <=? h) && (h <? dg_hash_size g)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

(* ========================================================================== *)
(** ** 2. The view at level 0                                                 *)
(* ========================================================================== *)

Lemma l0_view_eq : forall t, dg_level (d_cfg t) = 0 ->
  l0_view t = setD_ls (setL_insert 0 (unpark (d_cfg t) (ts_matches (d_ts t))
                         (setL_blockstart (ls_strstart (d_ls t)) (d_ls t)))) t.
Proof.
  intros [c st lf w ts l sm] E. cbn [d_cfg] in E.
  unfold l0_view, park_view, ins_view. cbn [d_cfg d_ts d_ls setD_ls]. rewrite E. reflexivity.
Qed.

Lemma l0v_cfg0 : forall t, d_cfg (l0_view t) = d_cfg t.
Proof.
  intros [c st lf w ts l sm]. unfold l0_view, park_view, ins_view. cbn [d_cfg d_ts d_ls setD_ls].
  destruct (Z.eqb (dg_level c) 0); reflexivity.
Qed.

Section View.
  Variable t : DSt.
  Hypothesis L0 : dg_level (d_cfg t) = 0.

  Lemma l0v_ls : d_ls (l0_view t) = setL_insert 0 (unpark (d_cfg t) (ts_matches (d_ts t))
                                       (setL_blockstart (ls_strstart (d_ls t)) (d_ls t))).
  Proof using t L0. rewrite (l0_view_eq t L0). destruct t. reflexivity. Qed.

  Lemma l0v_cfg : d_cfg (l0_view t) = d_cfg t.
  Proof using t L0. rewrite (l0_view_eq t L0). destruct t. reflexivity. Qed.
  Lemma l0v_wrap : d_wrap (l0_view t) = d_wrap t.
  Proof using t L0. rewrite (l0_view_eq t L0). destruct t. reflexivity. Qed.
  Lemma l0v_ts : d_ts (l0_view t) = d_ts t.
  Proof using t L0. rewrite (l0_view_eq t L0). destruct t. reflexivity. Qed.
  Lemma l0v_strm : d_strm (l0_view t) = d_strm t.
  Proof using t L0. rewrite (l0_view_eq t L0). destruct t. reflexivity. Qed.

  Lemma l0v_ss : ls_strstart (d_ls (l0_view t)) = ls_strstart (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_strstart. reflexivity. Qed.
  Lemma l0v_bs : ls_blockstart (d_ls (l0_view t)) = ls_strstart (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_blockstart. reflexivity. Qed.
  Lemma l0v_la : ls_lookahead (d_ls (l0_view t)) = ls_lookahead (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_lookahead. reflexivity. Qed.
  Lemma l0v_win : ls_window (d_ls (l0_view t)) = ls_window (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_window. reflexivity. Qed.
  Lemma l0v_wsz : ls_windowsize (d_ls (l0_view t)) = ls_windowsize (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_windowsize. reflexivity. Qed.
  Lemma l0v_ins : ls_insert (d_ls (l0_view t)) = 0.
  Proof. rewrite l0v_ls. reflexivity. Qed.
  Lemma l0v_ma : ls_matchavail (d_ls (l0_view t)) = ls_matchavail (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_matchavail. reflexivity. Qed.
  Lemma l0v_ml : ls_matchlen (d_ls (l0_view t)) = ls_matchlen (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_matchlen. reflexivity. Qed.
  Lemma l0v_pl : ls_prevlen (d_ls (l0_view t)) = ls_prevlen (d_ls t).
  Proof using t L0. rewrite l0v_ls. lsimp. rewrite unpark_prevlen. reflexivity. Qed.
  Lemma l0v_ms : ls_matchstart (d_ls (l0_view t)) = ls_matchstart (d_ls t).
  Proof. rewrite l0v_ls. lsimp. rewrite unpark_matchstart. reflexivity. Qed.
End View.

(** WinInv reads only the window, strstart, lookahead and the window size. *)
Lemma wininv_same : forall g slid l l' st,
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> ls_windowsize l' = ls_windowsize l ->
  ls_window l' = ls_window l -> WinInv g slid l st -> WinInv g slid l' st.
Proof.
  intros g slid l l' st E1 E2 E3 E4 [A B C D F G H I J K].
  constructor; rewrite ?E1, ?E2, ?E3, ?E4; assumption.
Qed.

Lemma wininv_view : forall g slid t, dg_level (d_cfg t) = 0 ->
  WinInv g slid (d_ls t) (d_strm t) <-> WinInv g slid (d_ls (l0_view t)) (d_strm (l0_view t)).
Proof.
  intros g slid t L0. rewrite (l0v_strm t L0). split; intros H.
  - apply (wininv_same g slid (d_ls t)); [exact (l0v_ss t L0) | exact (l0v_la t L0) | exact (l0v_wsz t L0)
                                         | exact (l0v_win t L0) | exact H].
  - apply (wininv_same g slid (d_ls (l0_view t))); [symmetry; exact (l0v_ss t L0) | symmetry; exact (l0v_la t L0)
                                                   | symmetry; exact (l0v_wsz t L0) | symmetry; exact (l0v_win t L0)
                                                   | exact H].
Qed.

(* ========================================================================== *)
(** ** 3. The chain clause                                                    *)
(* ========================================================================== *)

(** A cleared head: no inserted position. *)
Lemma chaincl_empty : forall g l,
  (forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL) -> ls_insert l = 0 -> ls_lookahead l < MIN_MATCH ->
  ChainCl g (fun _ => False) l.
Proof.
  intros g l Hh Hi Hla. constructor.
  - constructor; try (intros p Hp; exact (False_ind _ Hp)).
    + intros h Hr. left. exact (Hh h Hr).
    + intros h Hr Hgt. exfalso. rewrite (Hh h Hr) in Hgt. unfold flr, NIL in Hgt. lia.
  - intros p Hp. exact (False_ind _ Hp).
  - exact Hi.
  - unfold SyncOK. intros _ H3. lia.
Qed.

(** An append above [strstart] and a [strstart] advance, no insert. *)
Lemma chain_view_ext : forall g wbits hbits Ins l l',
  GeomOk2 g wbits hbits -> ChainCl g Ins l -> ls_lookahead l = 0 ->
  ls_lookahead l' = 0 -> ls_prev l' = ls_prev l -> ls_head l' = ls_head l -> ls_insert l' = 0 ->
  ls_strstart l <= ls_strstart l' -> arr_eq_on (ls_window l) (ls_window l') 0 (ls_strstart l) ->
  ChainCl g Ins l'.
Proof.
  intros g wbits hbits Ins l l' Hg Hc Hla Hla' Hp Hh Hi Hss Hext.
  destruct Hc as [Hinv Hhi Hins0 Hsync].
  assert (Hext' : arr_eq_on (ls_window l) (ls_window l') 0 (ls_strstart l + ls_lookahead l))
    by (rewrite Hla, Z.add_0_r; exact Hext).
  assert (Hinv1 : ChainInv g (ls_window l') (ls_prev l) (ls_head l) (ls_strstart l) (ls_lookahead l) Ins).
  { eapply (window_ext_inv g wbits hbits);
      first [ exact Hinv | exact Hext'
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ]. }
  assert (Hinv2 : ChainInv g (ls_window l') (ls_prev l) (ls_head l) (ls_strstart l') (ls_lookahead l') Ins).
  { eapply (flr_advance g wbits hbits);
      first [ exact Hinv1
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ]. }
  constructor.
  - rewrite Hp, Hh. exact Hinv2.
  - intros p Hq. specialize (Hhi p Hq). lia.
  - exact Hi.
  - unfold SyncOK. intros _ H3. rewrite Hla' in H3. unfold MIN_MATCH in H3. lia.
Qed.

(** A parked slide, repaired by [slide_hash]. *)
Lemma chain_view_slide0 : forall g wbits hbits Ins l l',
  GeomOk2 g wbits hbits -> ChainCl g Ins l -> ls_lookahead l = 0 ->
  dg_w_size g <= ls_strstart l <= 2 * dg_w_size g ->
  ls_window l' = win_move 0 (dg_w_size g) (ls_strstart l - dg_w_size g) (ls_window l) ->
  ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_strstart l' = ls_strstart l - dg_w_size g -> ls_lookahead l' = 0 -> ls_insert l' = 0 ->
  ChainCl g (fun p => 0 <= p /\ Ins (p + dg_w_size g)) (slide_hash g l').
Proof.
  intros g wbits hbits Ins l l' Hg Hc Hla Hss Hw Hp Hh Hs Hla' Hi.
  destruct Hc as [Hinv Hhi Hins0 Hsync].
  pose proof (g2_u16 _ _ _ Hg) as Hu.
  constructor.
  - eapply (slide_hash_inv g wbits hbits);
      first [ exact Hinv
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg))
            | rewrite Hla, Z.add_0_r; exact Hw
            | exact Hp | exact Hh | exact Hs | rewrite Hla; exact Hla' | lia ].
  - intros p [Hp0 Hq]. specialize (Hhi _ Hq). unfold slide_hash. cbv zeta. lsimp. lia.
  - unfold slide_hash. cbv zeta. lsimp. exact Hi.
  - unfold SyncOK, slide_hash. cbv zeta. lsimp. intros _ H3. rewrite Hla' in H3. unfold MIN_MATCH in H3. lia.
Qed.

(* ========================================================================== *)
(** ** 4. DsInv at the view, rebuilt                                          *)
(* ========================================================================== *)

(** What level 0 never moves in the tree state: stored blocks and markers only [set_bw], slides [set_matches]. *)
Definition ts_same (a b : TSt) : Prop :=
  ts_trees b = ts_trees a /\ ts_symbuf b = ts_symbuf a /\ ts_symnext b = ts_symnext a
  /\ ts_blcount b = ts_blcount a /\ ts_optlen b = ts_optlen a /\ ts_statlen b = ts_statlen a.

Lemma ts_same_refl : forall a, ts_same a a.
Proof. intros a. repeat split. Qed.

Lemma ts_same_trans : forall a b c, ts_same a b -> ts_same b c -> ts_same a c.
Proof.
  intros a b c (B1 & B2 & B3 & B4 & B5 & B6) (C1 & C2 & C3 & C4 & C5 & C6).
  repeat split; congruence.
Qed.

Lemma ts_same_bw : forall a b, ts_same a (set_bw b a).
Proof. intros a b. repeat split. Qed.

Lemma ts_same_matches : forall a m, ts_same a (set_matches m a).
Proof. intros a m. repeat split. Qed.

Lemma dfsnap_same : forall a b, DfSnap a -> ts_same a b -> DfSnap b.
Proof.
  intros a b (Ht & Ho & Hs) (B1 & B2 & B3 & B4 & B5 & B6).
  unfold DfSnap, ZRTreeInv in *. rewrite B1, B4, B5, B6. exact (conj Ht (conj Ho Hs)).
Qed.

Lemma dsv_rebuild : forall g wrap slid Ins slid' Ins' t t',
  dg_level g = 0 ->
  DsInv g wrap slid Ins [] (l0_view t) ->
  d_cfg t' = g -> d_wrap t' = wrap ->
  WinInv g slid' (d_ls t') (d_strm t') -> CkInv wrap (d_strm t') ->
  ChainCl g Ins' (d_ls (l0_view t')) ->
  ts_same (d_ts t) (d_ts t') ->
  ls_matchavail (d_ls t') = ls_matchavail (d_ls t) -> ls_matchlen (d_ls t') = ls_matchlen (d_ls t) ->
  ls_prevlen (d_ls t') = ls_prevlen (d_ls t) ->
  DsInv g wrap slid' Ins' [] (l0_view t').
Proof.
  intros g wrap slid Ins slid' Ins' t t' L0 H Hc Hw Hwin Hck Hch Hts Hma Hml Hpl.
  destruct H as [Hcfg Hwr Hwin0 Hck0 Hch0 Hbuf Hfreq Henc Hres Hbb0 Hbble Hma0 Hma1 Hcand Hpl0 Hml0 Hsn].
  assert (L0t : dg_level (d_cfg t) = 0) by (rewrite <- (l0v_cfg0 t), Hcfg; exact L0).
  assert (L0t' : dg_level (d_cfg t') = 0) by (rewrite Hc; exact L0).
  rewrite (l0v_ts t L0t) in Hbuf, Hfreq, Hsn.
  rewrite (l0v_ma t L0t), (l0v_bs t L0t), (l0v_ss t L0t) in Hbble.
  rewrite (l0v_ma t L0t) in Hma0.
  assert (Ema : ls_matchavail (d_ls t) = 0) by lia.
  destruct Hts as (T1 & T2 & T3 & T4 & T5 & T6).
  constructor.
  - rewrite (l0v_cfg t' L0t'). exact Hc.
  - rewrite (l0v_wrap t' L0t'). exact Hw.
  - apply (proj1 (wininv_view g slid' t' L0t')). exact Hwin.
  - rewrite (l0v_strm t' L0t'). exact Hck.
  - exact Hch.
  - rewrite (l0v_ts t' L0t'), T2, T3. exact Hbuf.
  - rewrite (l0v_ts t' L0t'). unfold FreqInv in *. rewrite T1. exact Hfreq.
  - exact Henc.
  - rewrite (l0v_bs t' L0t'), (l0v_ss t' L0t'), (l0v_ma t' L0t'), Hma, Ema, Z.sub_0_r. reflexivity.
  - rewrite (l0v_bs t' L0t'). pose proof (wi_slid _ _ _ _ Hwin). pose proof (wi_ss _ _ _ _ Hwin). lia.
  - rewrite (l0v_bs t' L0t'), (l0v_ss t' L0t'), (l0v_ma t' L0t'), Hma, Ema. lia.
  - left. rewrite (l0v_ma t' L0t'), Hma. exact Ema.
  - intros E. rewrite (l0v_ma t' L0t'), Hma, Ema in E. discriminate E.
  - unfold MatchCand. intros H3. exfalso. rewrite (l0v_ml t' L0t'), Hml in H3.
    unfold MatchCand in Hcand. rewrite (l0v_ml t L0t) in Hcand. destruct (Hcand H3) as (E1 & _).
    rewrite (l0v_ma t L0t), Ema in E1. discriminate E1.
  - rewrite (l0v_pl t' L0t'), Hpl. rewrite (l0v_pl t L0t) in Hpl0. exact Hpl0.
  - rewrite (l0v_ml t' L0t'), Hml. rewrite (l0v_ml t L0t) in Hml0. exact Hml0.
  - rewrite (l0v_ts t' L0t'), T3. exact Hsn.
Qed.

(** The parts a walk reads back out of [DsInv] at the view. *)
Lemma dsv_parts : forall g wrap slid Ins t, dg_level (d_cfg t) = 0 ->
  DsInv g wrap slid Ins [] (l0_view t) ->
  d_cfg t = g /\ d_wrap t = wrap /\ WinInv g slid (d_ls t) (d_strm t) /\ CkInv wrap (d_strm t)
  /\ ChainCl g Ins (d_ls (l0_view t)) /\ ls_matchavail (d_ls t) = 0 /\ ls_matchlen (d_ls t) < MIN_MATCH.
Proof.
  intros g wrap slid Ins t L0 H.
  destruct H as [Hcfg Hwr Hwin0 Hck0 Hch0 Hbuf Hfreq Henc Hres Hbb0 Hbble Hma0 Hma1 Hcand Hpl0 Hml0 Hsn].
  rewrite (l0v_ma t L0), (l0v_bs t L0), (l0v_ss t L0) in Hbble.
  rewrite (l0v_ma t L0) in Hma0.
  assert (Ema : ls_matchavail (d_ls t) = 0) by lia.
  split; [rewrite <- (l0v_cfg t L0); exact Hcfg|].
  split; [rewrite <- (l0v_wrap t L0); exact Hwr|].
  split; [apply (proj2 (wininv_view g slid t L0)); exact Hwin0|].
  split; [rewrite <- (l0v_strm t L0); exact Hck0|].
  split; [exact Hch0|].
  split; [exact Ema|].
  destruct (Z.lt_ge_cases (ls_matchlen (d_ls t)) MIN_MATCH) as [Hlt|Hge]; [exact Hlt|].
  exfalso. unfold MatchCand in Hcand. rewrite (l0v_ml t L0) in Hcand. destruct (Hcand Hge) as (E1 & _).
  rewrite (l0v_ma t L0), Ema in E1. discriminate E1.
Qed.
