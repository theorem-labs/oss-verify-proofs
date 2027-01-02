(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2HRFill — M2 at the huff / rle classes: the fill from a parked insert, through DsInvH's and DsInvR's
      views (       ,           )

    M2's open state lets [insert] be parked (            's [DsInvP]: DsInv at SwPend's [ins_view], with
    [pend_ok]).  A huff / rle state can carry a parked insert: M3 enters it from an SF0 state at a block boundary,
    and the slow and fast tails park the insert.  deflate_huff / deflate_rle never read the hash, but their fills
    drain the parked inserts into it, so the chains stay what DsInv says.

    - [fill_if_ih] / [fill_if_ims_any]: the fill of a state with [ins_h := h] (resp. also [match_start := m]) is the
      fill of the state, up to those fields, at ANY [insert].  DrFill's [fill_if_ims] is the [insert = 0] case;
      with inserts parked, fill_window's seed overwrites [ins_h] before it reads it, and its insert loop never reads
      [match_start].
    - [DsInvHP] / [DsInvRP]: DsInvH / DsInvR at the view, with [pend_ok]; [fill_pend_h] / [fill_pend_r]: SwPend's
      [fill_pend] through those views.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwInv Core.SwPend Core.DhPre Core.DrFill Core.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Pend.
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
       setL_highwater setL_windowsize fst snd] in *.

(** ** 1. The fill, up to [ins_h], at any [insert] *)

(** Two LSt equal but for [ins_h]. *)
Definition heq (a b : LSt) : Prop := setL_insh 0 a = setL_insh 0 b.

Lemma heq_witness : forall a b, heq a b -> a = setL_insh (ls_insh a) b.
Proof.
  intros [w p hd i bs ml pm ma ss ms la pl ins hw ws] [w' p' hd' i' bs' ml' pm' ma' ss' ms' la' pl' ins' hw' ws'] H.
  unfold heq, setL_insh in H. cbn in H. injection H; intros; subst. reflexivity.
Qed.

Lemma fw_seed_heq : forall g a b, heq a b -> heq (fw_seed g a) (fw_seed g b).
Proof.
  intros g a b Hab.
  rewrite (heq_witness a b Hab).
  set (h := ls_insh a). clearbody h.
  unfold fw_seed. lsimp.
  destruct (Z.leb MIN_MATCH (ls_lookahead b + ls_insert b)); reflexivity.
Qed.

Lemma fw_step_heq : forall g wrap a b st,
  heq a b ->
  fst (fst (fw_step g wrap a st)) = fst (fst (fw_step g wrap b st))
  /\ heq (snd (fst (fw_step g wrap a st))) (snd (fst (fw_step g wrap b st)))
  /\ snd (fw_step g wrap a st) = snd (fw_step g wrap b st).
Proof.
  intros g wrap a b st Hab.
  rewrite (heq_witness a b Hab).
  set (h := ls_insh a). clearbody h.
  unfold fw_step. cbv zeta. lsimp.
  destruct (Z.leb (dg_w_size g + dg_max_dist g) (ls_strstart b)); lsimp.
  - destruct (Z.ltb (ls_strstart b - dg_w_size g) (ls_insert b)); lsimp;
      unfold slide_hash; lsimp;
      (destruct (Z.eqb (zlen (zs_in st)) 0); lsimp;
       [repeat split; reflexivity | repeat split; try reflexivity; apply fw_seed_heq; reflexivity]).
  - destruct (Z.eqb (zlen (zs_in st)) 0); lsimp.
    + repeat split; reflexivity.
    + repeat split; try reflexivity. apply fw_seed_heq; reflexivity.
Qed.

Lemma fw_loop_heq : forall fuel g wrap a b st,
  heq a b ->
  heq (fst (fw_loop fuel g wrap a st)) (fst (fw_loop fuel g wrap b st))
  /\ snd (fw_loop fuel g wrap a st) = snd (fw_loop fuel g wrap b st).
Proof.
  induction fuel as [|f IH]; intros g wrap a b st Hab.
  - cbn [fw_loop fst snd]. split; [exact Hab | reflexivity].
  - cbn [fw_loop].
    destruct (fw_step_heq g wrap a b st Hab) as (E1 & E2 & E3).
    destruct (fw_step g wrap a st) as [[ba la] sta].
    destruct (fw_step g wrap b st) as [[bb lb] stb].
    cbn [fst snd] in *. subst ba sta.
    destruct bb.
    + cbn [fst snd]. split; [exact E2 | reflexivity].
    + assert (Ela : ls_lookahead la = ls_lookahead lb)
        by (rewrite (heq_witness la lb E2); reflexivity).
      rewrite Ela.
      destruct ((Z.ltb (ls_lookahead lb) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in stb)) 0)).
      * exact (IH g wrap la lb stb E2).
      * cbn [fst snd]. split; [exact E2 | reflexivity].
Qed.

Lemma fw_highwater_heq : forall a b, heq a b -> heq (fw_highwater a) (fw_highwater b).
Proof.
  intros a b Hab. rewrite (heq_witness a b Hab).
  set (h := ls_insh a). clearbody h.
  unfold fw_highwater. lsimp.
  destruct (Z.ltb (ls_highwater b) (ls_windowsize b)); [|reflexivity].
  destruct (Z.ltb (ls_highwater b) (ls_strstart b + ls_lookahead b)); [reflexivity|].
  destruct (Z.ltb (ls_highwater b) (ls_strstart b + ls_lookahead b + WIN_INIT)); reflexivity.
Qed.

Lemma fill_window_heq : forall g wrap h l st,
  heq (fst (fill_window g wrap (setL_insh h l) st)) (fst (fill_window g wrap l st))
  /\ snd (fill_window g wrap (setL_insh h l) st) = snd (fill_window g wrap l st).
Proof.
  intros g wrap h l st.
  unfold fill_window. cbn [fst snd].
  assert (H0 : heq (setL_insh h l) l) by reflexivity.
  destruct (fw_loop_heq (Z.to_nat (zlen (zs_in st)) + 2) g wrap (setL_insh h l) l st H0) as (E1 & E2).
  split; [apply fw_highwater_heq; exact E1 | exact E2].
Qed.

(** The fill of a state with [ins_h := h] is the fill of the state, up to [ins_h]: any [insert]. *)
Lemma fill_if_ih : forall b h s,
  exists h', fill_if b (setD_ls (setL_insh h (d_ls s)) s) = setD_ls (setL_insh h' (d_ls (fill_if b s))) (fill_if b s).
Proof.
  intros b h s.
  unfold fill_if. destruct b.
  - cbv zeta. cbn [d_cfg d_wrap d_ls d_strm setD_ls setD_strm].
    destruct (fill_window_heq (d_cfg s) (d_wrap s) h (d_ls s) (d_strm s)) as (E1 & E2).
    set (X := fst (fill_window (d_cfg s) (d_wrap s) (setL_insh h (d_ls s)) (d_strm s))) in *.
    exists (ls_insh X).
    rewrite (heq_witness _ _ E1) at 1. rewrite E2. destruct s. reflexivity.
  - exists h. reflexivity.
Qed.

(** ** 2. The fill, up to [ins_h] and [match_start], at any [insert] *)

Lemma fw_insert_ms : forall f g str m l,
  fw_insert f g str (setL_matchstart m l) = setL_matchstart m (fw_insert f g str l).
Proof.
  induction f as [|f IH]; intros g str m l; [reflexivity|].
  cbn [fw_insert]. cbv zeta. lsimp.
  destruct (Z.eqb (ls_insert l) 0); [reflexivity|].
  destruct (Z.ltb _ MIN_MATCH).
  - reflexivity.
  - rewrite <- IH. reflexivity.
Qed.

Lemma fw_seed_ieq_any : forall g a b, ieq a b -> ieq (fw_seed g a) (fw_seed g b).
Proof.
  intros g a b Hab.
  rewrite (ieq_witness a b Hab). unfold rset.
  set (h := ls_insh a). set (m := ls_matchstart a). clearbody h m.
  unfold fw_seed. lsimp.
  destruct (Z.leb MIN_MATCH (ls_lookahead b + ls_insert b)); [|reflexivity].
  match goal with
  | |- ieq (fw_insert ?n g ?str (setL_insh ?h1 _)) _ =>
      change (setL_insh h1 (setL_matchstart m (setL_insh h b))) with (setL_matchstart m (setL_insh h1 b));
      rewrite fw_insert_ms
  end.
  reflexivity.
Qed.

Lemma fw_step_ieq_any : forall g wrap a b st,
  ieq a b ->
  fst (fst (fw_step g wrap a st)) = fst (fst (fw_step g wrap b st))
  /\ ieq (snd (fst (fw_step g wrap a st))) (snd (fst (fw_step g wrap b st)))
  /\ snd (fw_step g wrap a st) = snd (fw_step g wrap b st).
Proof.
  intros g wrap a b st Hab.
  rewrite (ieq_witness a b Hab). unfold rset.
  set (h := ls_insh a). set (m := ls_matchstart a). clearbody h m.
  unfold fw_step. cbv zeta. lsimp.
  destruct (Z.leb (dg_w_size g + dg_max_dist g) (ls_strstart b)); lsimp.
  - destruct (Z.ltb (ls_strstart b - dg_w_size g) (ls_insert b)); lsimp;
      unfold slide_hash; lsimp;
      (destruct (Z.eqb (zlen (zs_in st)) 0); lsimp;
       [repeat split; reflexivity | repeat split; try reflexivity; apply fw_seed_ieq_any; reflexivity]).
  - destruct (Z.eqb (zlen (zs_in st)) 0); lsimp.
    + repeat split; reflexivity.
    + repeat split; try reflexivity. apply fw_seed_ieq_any; reflexivity.
Qed.

Lemma fw_loop_ieq_any : forall fuel g wrap a b st,
  ieq a b ->
  ieq (fst (fw_loop fuel g wrap a st)) (fst (fw_loop fuel g wrap b st))
  /\ snd (fw_loop fuel g wrap a st) = snd (fw_loop fuel g wrap b st).
Proof.
  induction fuel as [|f IH]; intros g wrap a b st Hab.
  - cbn [fw_loop fst snd]. split; [exact Hab | reflexivity].
  - cbn [fw_loop].
    destruct (fw_step_ieq_any g wrap a b st Hab) as (E1 & E2 & E3).
    destruct (fw_step g wrap a st) as [[ba la] sta].
    destruct (fw_step g wrap b st) as [[bb lb] stb].
    cbn [fst snd] in *. subst ba sta.
    destruct bb.
    + cbn [fst snd]. split; [exact E2 | reflexivity].
    + assert (Ela : ls_lookahead la = ls_lookahead lb)
        by (rewrite (ieq_witness la lb E2); reflexivity).
      rewrite Ela.
      destruct ((Z.ltb (ls_lookahead lb) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in stb)) 0)).
      * exact (IH g wrap la lb stb E2).
      * cbn [fst snd]. split; [exact E2 | reflexivity].
Qed.

Lemma fill_window_ieq_any : forall g wrap h m l st,
  ieq (fst (fill_window g wrap (rset h m l) st)) (fst (fill_window g wrap l st))
  /\ snd (fill_window g wrap (rset h m l) st) = snd (fill_window g wrap l st).
Proof.
  intros g wrap h m l st.
  unfold fill_window. cbn [fst snd].
  destruct (fw_loop_ieq_any (Z.to_nat (zlen (zs_in st)) + 2) g wrap (rset h m l) l st (ieq_rset h m l))
    as (E1 & E2).
  split; [apply fw_highwater_ieq; exact E1 | exact E2].
Qed.

(** DrFill's [fill_if_ims] at any [insert]. *)
Lemma fill_if_ims_any : forall b h m s,
  exists h' m', fill_if b (setD_ls (rset h m (d_ls s)) s)
                = setD_ls (rset h' m' (d_ls (fill_if b s))) (fill_if b s).
Proof.
  intros b h m s.
  unfold fill_if. destruct b.
  - cbv zeta. cbn [d_cfg d_wrap d_ls d_strm setD_ls setD_strm].
    destruct (fill_window_ieq_any (d_cfg s) (d_wrap s) h m (d_ls s) (d_strm s)) as (E1 & E2).
    set (X := fst (fill_window (d_cfg s) (d_wrap s) (rset h m (d_ls s)) (d_strm s))) in *.
    exists (ls_insh X), (ls_matchstart X).
    rewrite (ieq_witness _ _ E1) at 1. rewrite E2. destruct s. reflexivity.
  - exists h, m. reflexivity.
Qed.

(** ** 3. The parked forms of DsInvH / DsInvR, and the fill *)

Definition DsInvHP (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (t : DSt) : Prop :=
  DsInvH g wrap slid Ins toks (ins_view t) /\ pend_ok Ins t.

Definition DsInvRP (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (t : DSt) : Prop :=
  DsInvR g wrap slid Ins toks (ins_view t) /\ pend_ok Ins t.

Lemma ins_view_insh : forall h t,
  ins_view (setD_ls (setL_insh h (d_ls t)) t) = setD_ls (setL_insh h (d_ls (ins_view t))) (ins_view t).
Proof. intros h []. reflexivity. Qed.

Lemma ins_view_rset : forall h m t,
  ins_view (setD_ls (rset h m (d_ls t)) t) = setD_ls (rset h m (d_ls (ins_view t))) (ins_view t).
Proof. intros h m []. reflexivity. Qed.

Lemma pend_ok_insh : forall Ins h t, pend_ok Ins (setD_ls (setL_insh h (d_ls t)) t) <-> pend_ok Ins t.
Proof. intros Ins h []. unfold pend_ok. cbn. tauto. Qed.

Lemma pend_ok_rset : forall Ins h m t, pend_ok Ins (setD_ls (rset h m (d_ls t)) t) <-> pend_ok Ins t.
Proof. intros Ins h m []. unfold pend_ok. cbn. tauto. Qed.

(** DsInvHP is DsInvP up to [ins_h]; DsInvRP up to [ins_h] and [match_start]. *)
Lemma dsinvhp_iff : forall g wrap slid Ins toks t,
  DsInvHP g wrap slid Ins toks t <-> exists h, DsInvP g wrap slid Ins toks (setD_ls (setL_insh h (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t. unfold DsInvHP, DsInvH, DsInvP. split.
  - intros [[h H] Hp]. exists h. rewrite ins_view_insh. split; [exact H | apply pend_ok_insh; exact Hp].
  - intros [h [H Hp]]. rewrite ins_view_insh in H. split; [exists h; exact H | apply (pend_ok_insh _ h); exact Hp].
Qed.

Lemma dsinvrp_iff : forall g wrap slid Ins toks t,
  DsInvRP g wrap slid Ins toks t <-> exists h m, DsInvP g wrap slid Ins toks (setD_ls (rset h m (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t. unfold DsInvRP, DsInvR, DsInvP. split.
  - intros [[h [m H]] Hp]. exists h, m. rewrite ins_view_rset. split; [exact H | apply pend_ok_rset; exact Hp].
  - intros [h [m [H Hp]]]. rewrite ins_view_rset in H.
    split; [exists h, m; exact H | apply (pend_ok_rset _ h m); exact Hp].
Qed.

(** With no insert parked, the parked form is the plain one. *)
Lemma dsinvhp_of_dsinvh : forall g wrap slid Ins toks t, DsInvH g wrap slid Ins toks t -> DsInvHP g wrap slid Ins toks t.
Proof.
  intros g wrap slid Ins toks t [h H].
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ H)) as E0. cbn [d_ls setD_ls] in E0. lsimp.
  assert (Ev : ins_view t = t) by exact (ins_view_id t E0).
  split; [rewrite Ev; exists h; exact H|].
  pose proof (pend_of_dsinv _ _ _ _ _ _ H) as [_ Hp]. apply (pend_ok_insh _ h). exact Hp.
Qed.

Lemma dsinvrp_of_dsinvr : forall g wrap slid Ins toks t, DsInvR g wrap slid Ins toks t -> DsInvRP g wrap slid Ins toks t.
Proof.
  intros g wrap slid Ins toks t [h [m H]].
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ H)) as E0. cbn [d_ls setD_ls] in E0. unfold rset in E0. lsimp.
  assert (Ev : ins_view t = t) by exact (ins_view_id t E0).
  split; [rewrite Ev; exists h, m; exact H|].
  pose proof (pend_of_dsinv _ _ _ _ _ _ H) as [_ Hp]. apply (pend_ok_rset _ h m). exact Hp.
Qed.

(** ... and with the parked inserts drained, it is the plain one again. *)
Lemma dsinvh_of_hp : forall g wrap slid Ins toks t, ls_insert (d_ls t) = 0 ->
  DsInvHP g wrap slid Ins toks t -> DsInvH g wrap slid Ins toks t.
Proof. intros g wrap slid Ins toks t E [H _]. rewrite (ins_view_id t E) in H. exact H. Qed.

Lemma dsinvr_of_rp : forall g wrap slid Ins toks t, ls_insert (d_ls t) = 0 ->
  DsInvRP g wrap slid Ins toks t -> DsInvR g wrap slid Ins toks t.
Proof. intros g wrap slid Ins toks t E [H _]. rewrite (ins_view_id t E) in H. exact H. Qed.

(** The window invariant reads only the window, strstart, lookahead and the window size. *)
Lemma wininv_view : forall g slid l l' st,
  ls_window l' = ls_window l -> ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l ->
  ls_windowsize l' = ls_windowsize l -> WinInv g slid l st -> WinInv g slid l' st.
Proof.
  intros g slid l l' st Ew Es El Ez [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  constructor; rewrite ?Ew, ?Es, ?El, ?Ez; assumption.
Qed.

(** The fill's [StepPres] on the real states. *)
Lemma fill_steppres : forall b g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  exists slid', StepPres g slid slid' (d_ls s) (d_ls (fill_if b s)) (d_strm s) (d_strm (fill_if b s)).
Proof.
  intros b g slid s Hg Ecfg HW HK. destruct b.
  - unfold fill_if. cbv zeta. cbn [d_ls d_strm setD_ls setD_strm]. rewrite Ecfg.
    destruct (fill_window_pres g (d_wrap s) (d_ls s) (d_strm s) slid Hg HW HK) as (slid' & HP & _).
    exists slid'. exact HP.
  - exists slid. exact (steppres_refl g slid (d_ls s) (d_strm s) HW).
Qed.

(** What the fill needs, read off the parked form at any view. *)
Lemma view_facts : forall g wrap slid Ins toks s l,
  DsInv g wrap slid Ins toks (ins_view (setD_ls l s)) ->
  ls_window l = ls_window (d_ls s) -> ls_strstart l = ls_strstart (d_ls s) ->
  ls_lookahead l = ls_lookahead (d_ls s) -> ls_windowsize l = ls_windowsize (d_ls s) ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ CkInv (d_wrap s) (d_strm s).
Proof.
  intros g wrap slid Ins toks s l HI Ew Es El Ez.
  pose proof (di_win _ _ _ _ _ _ HI) as HW. pose proof (di_ck _ _ _ _ _ _ HI) as HK.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg. pose proof (di_wrap _ _ _ _ _ _ HI) as Ewr.
  unfold ins_view in HW, HK, Ecfg, Ewr. cbn [d_ls d_strm d_cfg d_wrap setD_ls] in HW, HK, Ecfg, Ewr.
  split; [exact Ecfg|]. split; [exact Ewr|]. split; [|rewrite Ewr; exact HK].
  refine (wininv_view g slid (setL_insert 0 l) (d_ls s) (d_strm s) _ _ _ _ HW); lsimp; congruence.
Qed.

(** SwPend's [fill_pend] through DsInvH's view. *)
Theorem fill_pend_h : forall b g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInvHP g wrap slid Ins toks s ->
  exists slid' Ins',
    DsInvHP g wrap slid' Ins' toks (fill_if b s)
    /\ StepPres g slid slid' (d_ls s) (d_ls (fill_if b s)) (d_strm s) (d_strm (fill_if b s))
    /\ d_ts (fill_if b s) = d_ts s
    /\ d_status (fill_if b s) = d_status s
    /\ d_cfg (fill_if b s) = d_cfg s
    /\ d_wrap (fill_if b s) = d_wrap s.
Proof.
  intros b g wbits hbits wrap slid Ins toks s Hg HP.
  apply dsinvhp_iff in HP. destruct HP as [h [HI Hp]].
  destruct (view_facts g wrap slid Ins toks s (setL_insh h (d_ls s)) HI eq_refl eq_refl eq_refl eq_refl)
    as (Ecfg0 & Ewr0 & HW0 & HK0).
  destruct (fill_steppres b g slid s (g2_geom _ _ _ Hg) Ecfg0 HW0 HK0) as (slid1 & HSP1).
  destruct (fill_pend b g wbits hbits wrap slid Ins toks _ Hg HI Hp)
    as (slid' & Ins' & HI' & Hp' & HSP & Ets & Est & Ecfg & Ewr).
  destruct (fill_if_ih b h s) as (h' & Ef).
  rewrite Ef in HI', Hp', HSP, Ets, Est, Ecfg, Ewr.
  exists slid', Ins'.
  split; [apply dsinvhp_iff; exists h'; exact (conj HI' Hp')|].
  pose proof (sp_ss _ _ _ _ _ _ _ HSP) as Ess. cbn [d_ls setD_ls] in Ess. lsimp.
  pose proof (sp_ss _ _ _ _ _ _ _ HSP1) as Ess1.
  assert (Esl : slid1 = slid') by lia. subst slid1.
  split; [exact HSP1|].
  cbn [d_ts d_status d_cfg d_wrap setD_ls] in Ets, Est, Ecfg, Ewr.
  split; [exact Ets|]. split; [exact Est|]. split; [exact Ecfg | exact Ewr].
Qed.

(** ... and through DsInvR's. *)
Theorem fill_pend_r : forall b g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInvRP g wrap slid Ins toks s ->
  exists slid' Ins',
    DsInvRP g wrap slid' Ins' toks (fill_if b s)
    /\ StepPres g slid slid' (d_ls s) (d_ls (fill_if b s)) (d_strm s) (d_strm (fill_if b s))
    /\ d_ts (fill_if b s) = d_ts s
    /\ d_status (fill_if b s) = d_status s
    /\ d_cfg (fill_if b s) = d_cfg s
    /\ d_wrap (fill_if b s) = d_wrap s.
Proof.
  intros b g wbits hbits wrap slid Ins toks s Hg HP.
  apply dsinvrp_iff in HP. destruct HP as [h [m [HI Hp]]].
  destruct (view_facts g wrap slid Ins toks s (rset h m (d_ls s)) HI eq_refl eq_refl eq_refl eq_refl)
    as (Ecfg0 & Ewr0 & HW0 & HK0).
  destruct (fill_steppres b g slid s (g2_geom _ _ _ Hg) Ecfg0 HW0 HK0) as (slid1 & HSP1).
  destruct (fill_pend b g wbits hbits wrap slid Ins toks _ Hg HI Hp)
    as (slid' & Ins' & HI' & Hp' & HSP & Ets & Est & Ecfg & Ewr).
  destruct (fill_if_ims_any b h m s) as (h' & m' & Ef).
  rewrite Ef in HI', Hp', HSP, Ets, Est, Ecfg, Ewr.
  exists slid', Ins'.
  split; [apply dsinvrp_iff; exists h', m'; exact (conj HI' Hp')|].
  pose proof (sp_ss _ _ _ _ _ _ _ HSP) as Ess. cbn [d_ls setD_ls] in Ess. unfold rset in Ess. lsimp.
  pose proof (sp_ss _ _ _ _ _ _ _ HSP1) as Ess1.
  assert (Esl : slid1 = slid') by lia. subst slid1.
  split; [exact HSP1|].
  cbn [d_ts d_status d_cfg d_wrap setD_ls] in Ets, Est, Ecfg, Ewr.
  split; [exact Ets|]. split; [exact Est|]. split; [exact Ecfg | exact Ewr].
Qed.
