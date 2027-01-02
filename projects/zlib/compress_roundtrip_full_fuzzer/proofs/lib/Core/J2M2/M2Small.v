(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Small — parked inserts only sit beside a short lookahead (J2-M2, RT side;             ,           )

    [ins_small t]: if inserts are parked ([insert <> 0]) then [lookahead + insert < MIN_MATCH].  zlib keeps it:
    the tails set insert with lookahead 0 (insert <= 2), and fill_window's [while (s->insert)] drain stops only at
    insert 0 or at [lookahead + insert < MIN_MATCH]; a slide only lowers insert.  It is what lets M2's walk split
    on the first fill: either the fill drains the parked inserts, or the input is spent and lookahead <= 1
    ([fill_small], [fill_short_drained]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwDrain
  Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Fill.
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
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       fst snd] in *.

Definition ins_small_l (l : LSt) : Prop := ls_insert l <> 0 -> ls_lookahead l + ls_insert l < MIN_MATCH.
Definition ins_small (t : DSt) : Prop := ins_small_l (d_ls t).

(** r1 (                 ,                     GAP): after level 0 (deflate_stored grows insert up to w_size) a
    state can hold many parked inserts beside NO lookahead, and a call with no new input keeps it so (fill_window
    breaks before its insert loop).  m2_open carries [ins_ok]: ins_small, or no lookahead. *)
Definition ins_ok_l (l : LSt) : Prop := ins_small_l l \/ ls_lookahead l = 0.
Definition ins_ok (t : DSt) : Prop := ins_ok_l (d_ls t).

Lemma ins_ok_of_small : forall t, ins_small t -> ins_ok t.
Proof. intros t H. left. exact H. Qed.

(** ** 1. The drain *)

Lemma fw_insert_small : forall f g str l, 0 <= ls_insert l -> (Z.to_nat (ls_insert l) < f)%nat ->
  ins_small_l (fw_insert f g str l) /\ 0 <= ls_insert (fw_insert f g str l)
  /\ ls_lookahead (fw_insert f g str l) = ls_lookahead l.
Proof.
  induction f as [|f IH]; intros g str l H0 Hf; [lia|].
  cbn [fw_insert].
  destruct (Z.eqb_spec (ls_insert l) 0) as [E|E].
  - split; [intros F; exfalso; exact (F E)|]. split; [lia | reflexivity].
  - cbv zeta.
    match goal with |- context [if Z.ltb (ls_lookahead ?l4 + ls_insert ?l4) MIN_MATCH then _ else _] =>
      destruct (Z.ltb_spec (ls_lookahead l4 + ls_insert l4) MIN_MATCH) as [L|L] end.
    + unfold ins_small_l. lsimp. split; [intros _; exact L|]. split; [lia | reflexivity].
    + match goal with |- context [fw_insert f g (str + 1) ?l4] =>
        destruct (IH g (str + 1) l4 ltac:(lsimp; lia) ltac:(lsimp; lia)) as (A & B & C) end.
      split; [exact A|]. split; [exact B|]. rewrite C. lsimp. reflexivity.
Qed.

Lemma fw_seed_small : forall g l, 0 <= ls_insert l ->
  ins_small_l (fw_seed g l) /\ 0 <= ls_insert (fw_seed g l) /\ ls_lookahead (fw_seed g l) = ls_lookahead l.
Proof.
  intros g l H0. unfold fw_seed.
  destruct (Z.leb_spec MIN_MATCH (ls_lookahead l + ls_insert l)) as [L|L].
  - cbv zeta.
    match goal with |- context [fw_insert ?k g ?s ?l'] =>
      destruct (fw_insert_small k g s l' ltac:(lsimp; lia) ltac:(lsimp; lia)) as (A & B & C) end.
    split; [exact A|]. split; [exact B|]. rewrite C. lsimp. reflexivity.
  - split; [intros _; exact L|]. split; [exact H0 | reflexivity].
Qed.

(** ** 2. One fill trip *)

Lemma fwp_pre_ins : forall g l, 0 <= ls_insert l -> 0 <= dg_max_dist g ->
  0 <= ls_insert (fst (fwp_pre g l)) <= ls_insert l
  /\ ls_lookahead (fst (fwp_pre g l)) = ls_lookahead l.
Proof.
  intros g l H0 Hmd. unfold fwp_pre. cbv zeta.
  destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l)) as [S|S]; cbn [fst].
  - unfold fwp_slide, slide_hash. cbv zeta. lsimp.
    match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb_spec a b) as [C|C] end;
      lsimp; split; lia.
  - split; [lia | reflexivity].
Qed.

Lemma fw_step_small : forall g wrap l st b l' st',
  0 <= ls_insert l -> 0 <= dg_max_dist g -> ins_small_l l ->
  fw_step g wrap l st = (b, l', st') ->
  ins_small_l l' /\ 0 <= ls_insert l'.
Proof.
  intros g wrap l st b l' st' H0 Hmd Hs E. rewrite fw_step_shape in E.
  destruct (fwp_pre_ins g l H0 Hmd) as (I1 & L1).
  destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ <- _.
  - split; [|lia]. intros N. rewrite L1. assert (ls_insert l <> 0) by lia. specialize (Hs H). lia.
  - match goal with |- context [fw_seed g ?l7] =>
      destruct (fw_seed_small g l7 ltac:(unfold fwp_blit; lsimp; lia)) as (A & B & _) end.
    split; assumption.
Qed.

Lemma fw_loop_small : forall f g wrap l st,
  0 <= ls_insert l -> 0 <= dg_max_dist g -> ins_small_l l ->
  ins_small_l (fst (fw_loop f g wrap l st)) /\ 0 <= ls_insert (fst (fw_loop f g wrap l st)).
Proof.
  induction f as [|f IH]; intros g wrap l st H0 Hmd Hs; cbn [fw_loop]; [split; assumption|].
  destruct (fw_step g wrap l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_small g wrap l st b l1 st1 H0 Hmd Hs E) as (A & B).
  destruct b; [split; assumption|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [exact (IH g wrap l1 st1 B Hmd A) | split; assumption].
Qed.

(** r1: the same with [ins_ok_l]: a trip that reads drains to ins_small; one that breaks on empty input keeps the
    lookahead (and only lowers insert). *)
Lemma fw_step_ok : forall g wrap l st b l' st',
  0 <= ls_insert l -> 0 <= dg_max_dist g -> ins_ok_l l ->
  fw_step g wrap l st = (b, l', st') ->
  ins_ok_l l' /\ 0 <= ls_insert l'.
Proof.
  intros g wrap l st b l' st' H0 Hmd Hs E. rewrite fw_step_shape in E.
  destruct (fwp_pre_ins g l H0 Hmd) as (I1 & L1).
  destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ <- _.
  - split; [|lia]. destruct Hs as [Hs | Hs].
    + left. intros N. rewrite L1. assert (ls_insert l <> 0) by lia. specialize (Hs H). lia.
    + right. rewrite L1. exact Hs.
  - match goal with |- context [fw_seed g ?l7] =>
      destruct (fw_seed_small g l7 ltac:(unfold fwp_blit; lsimp; lia)) as (A & B & _) end.
    split; [left; exact A | exact B].
Qed.

Lemma fw_loop_ok : forall f g wrap l st,
  0 <= ls_insert l -> 0 <= dg_max_dist g -> ins_ok_l l ->
  ins_ok_l (fst (fw_loop f g wrap l st)) /\ 0 <= ls_insert (fst (fw_loop f g wrap l st)).
Proof.
  induction f as [|f IH]; intros g wrap l st H0 Hmd Hs; cbn [fw_loop]; [split; assumption|].
  destruct (fw_step g wrap l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_ok g wrap l st b l1 st1 H0 Hmd Hs E) as (A & B).
  destruct b; [split; assumption|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [exact (IH g wrap l1 st1 B Hmd A) | split; assumption].
Qed.

Lemma fw_highwater_ins : forall l, ls_insert (fw_highwater l) = ls_insert l.
Proof.
  intros l. unfold fw_highwater. cbv zeta.
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) end; reflexivity.
Qed.

(** ** 3. The fill *)

Theorem fill_small : forall b t, 0 <= ls_insert (d_ls t) -> 0 <= dg_max_dist (d_cfg t) -> ins_small t ->
  ins_small (fill_if b t) /\ 0 <= ls_insert (d_ls (fill_if b t)).
Proof.
  intros [] t H0 Hmd Hs; [|split; assumption].
  unfold fill_if, fill_window, ins_small. cbv zeta. lsimp.
  destruct (fw_loop_small (Z.to_nat (zlen (zs_in (d_strm t))) + 2) (d_cfg t) (d_wrap t) (d_ls t) (d_strm t)
              H0 Hmd Hs) as (A & B).
  set (l1 := fst (fw_loop _ _ _ _ _)) in *.
  destruct (fw_highwater_ls l1) as (_ & Ehl & _).
  unfold ins_small_l in *. rewrite fw_highwater_ins, Ehl. split; assumption.
Qed.

(** r1: the fill keeps [ins_ok]. *)
Theorem fill_ok : forall b t, 0 <= ls_insert (d_ls t) -> 0 <= dg_max_dist (d_cfg t) -> ins_ok t ->
  ins_ok (fill_if b t) /\ 0 <= ls_insert (d_ls (fill_if b t)).
Proof.
  intros [] t H0 Hmd Hs; [|split; assumption].
  unfold fill_if, fill_window, ins_ok. cbv zeta. lsimp.
  destruct (fw_loop_ok (Z.to_nat (zlen (zs_in (d_strm t))) + 2) (d_cfg t) (d_wrap t) (d_ls t) (d_strm t)
              H0 Hmd Hs) as (A & B).
  set (l1 := fst (fw_loop _ _ _ _ _)) in *.
  destruct (fw_highwater_ls l1) as (_ & Ehl & _).
  unfold ins_ok_l, ins_small_l in *. rewrite fw_highwater_ins, Ehl. split; assumption.
Qed.

(** r1: a fill that leaves inserts parked has spent the input, and either lookahead + insert is below MIN_MATCH or
    there is no lookahead at all. *)
Theorem fill_short_ok : forall g slid t,
  GeomOk g -> d_cfg t = g -> WinInv g slid (d_ls t) (d_strm t) -> CkInv (d_wrap t) (d_strm t) ->
  0 <= ls_insert (d_ls t) -> 0 <= dg_max_dist g -> ins_ok t ->
  ls_insert (d_ls (ds_fill t)) <> 0 ->
  zs_in (d_strm (ds_fill t)) = []
  /\ (ls_lookahead (d_ls (ds_fill t)) + ls_insert (d_ls (ds_fill t)) < MIN_MATCH
      \/ ls_lookahead (d_ls (ds_fill t)) = 0).
Proof.
  intros g slid t Hg Ecfg HW HK H0 Hmd Hs Hn.
  destruct (fill_ok (ds_need t) t H0 ltac:(rewrite Ecfg; exact Hmd) Hs) as (Hs1 & H1).
  fold (ds_fill t) in Hs1, H1.
  assert (Hsm : ls_lookahead (d_ls (ds_fill t)) + ls_insert (d_ls (ds_fill t)) < MIN_MATCH
                \/ ls_lookahead (d_ls (ds_fill t)) = 0)
    by (destruct Hs1 as [Hs1 | Hs1]; [left; exact (Hs1 Hn) | right; exact Hs1]).
  split; [|exact Hsm].
  unfold ds_fill in *. destruct (ds_need t) eqn:En.
  - unfold fill_if in *. cbv zeta in *. lsimp. rewrite Ecfg in *.
    apply (fill_window_drain g (d_wrap t) (d_ls t) (d_strm t) slid Hg HW HK).
    + unfold ds_need in En. apply Z.ltb_lt in En. exact En.
    + unfold MIN_MATCH, MIN_LOOKAHEAD in *. lia.
  - exfalso. cbn [fill_if] in Hn, Hsm. unfold ds_need in En. apply Z.ltb_ge in En.
    unfold MIN_MATCH, MIN_LOOKAHEAD in *. lia.
Qed.

(** A fill that leaves inserts parked has spent the input, with lookahead below MIN_MATCH. *)
Theorem fill_short_drained : forall g slid t,
  GeomOk g -> d_cfg t = g -> WinInv g slid (d_ls t) (d_strm t) -> CkInv (d_wrap t) (d_strm t) ->
  0 <= ls_insert (d_ls t) -> 0 <= dg_max_dist g -> ins_small t ->
  ls_insert (d_ls (ds_fill t)) <> 0 ->
  zs_in (d_strm (ds_fill t)) = [] /\ ls_lookahead (d_ls (ds_fill t)) + ls_insert (d_ls (ds_fill t)) < MIN_MATCH.
Proof.
  intros g slid t Hg Ecfg HW HK H0 Hmd Hs Hn.
  destruct (fill_small (ds_need t) t H0 ltac:(rewrite Ecfg; exact Hmd) Hs) as (Hs1 & H1).
  fold (ds_fill t) in Hs1, H1.
  pose proof (Hs1 Hn) as Hsm. split; [|exact Hsm].
  unfold ds_fill in *. destruct (ds_need t) eqn:En.
  - unfold fill_if in *. cbv zeta in *. lsimp. rewrite Ecfg in *.
    apply (fill_window_drain g (d_wrap t) (d_ls t) (d_strm t) slid Hg HW HK).
    + unfold ds_need in En. apply Z.ltb_lt in En. exact En.
    + unfold MIN_MATCH, MIN_LOOKAHEAD in *. lia.
  - exfalso. cbn [fill_if] in Hn, Hsm. unfold ds_need in En. apply Z.ltb_ge in En.
    unfold MIN_MATCH, MIN_LOOKAHEAD in *. lia.
Qed.

(** ** 4. The tails park at most two inserts, with no lookahead *)

Lemma flush_block_ls : forall last s,
  d_ls (snd (flush_block last s)) = setL_blockstart (ls_strstart (d_ls s)) (d_ls s).
Proof.
  intros last s. unfold flush_block, flush_block_only. cbv zeta.
  match goal with |- context [flush_pending ?x] => destruct (flush_pending_frame x) as (Els & _) end.
  destruct (Z.eqb _ 0); cbn [snd]; rewrite Els; lsimp; reflexivity.
Qed.

Lemma flush_block_ins_la : forall last s,
  ls_insert (d_ls (snd (flush_block last s))) = ls_insert (d_ls s)
  /\ ls_lookahead (d_ls (snd (flush_block last s))) = ls_lookahead (d_ls s).
Proof. intros last s. rewrite flush_block_ls. split; reflexivity. Qed.

Theorem ds_tail_small : forall f e s, ls_lookahead (d_ls s) = 0 -> ins_small (snd (ds_tail f e true s)).
Proof.
  intros f e s Hla. unfold ds_tail. cbv zeta.
  set (s1 := if e && negb (Z.eqb (ls_matchavail (d_ls s)) 0) then _ else s).
  assert (E1 : ls_lookahead (d_ls s1) = ls_lookahead (d_ls s))
    by (unfold s1; destruct (e && negb (Z.eqb (ls_matchavail (d_ls s)) 0)); reflexivity).
  set (v := if Z.ltb (ls_strstart (d_ls s1)) (MIN_MATCH - 1) then ls_strstart (d_ls s1) else MIN_MATCH - 1).
  assert (Hv : v < MIN_MATCH)
    by (unfold v; destruct (Z.ltb_spec (ls_strstart (d_ls s1)) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia).
  set (s2 := setD_ls (setL_insert (if true then v else 0) (d_ls s1)) s1).
  assert (Hs2 : ins_small s2).
  { unfold ins_small, ins_small_l. change (ls_insert (d_ls s2)) with v.
    change (ls_lookahead (d_ls s2)) with (ls_lookahead (d_ls s1)). rewrite E1, Hla. intros _. lia. }
  assert (Hfb : forall last, ins_small (snd (flush_block last s2))).
  { intros last. unfold ins_small, ins_small_l. destruct (flush_block_ins_la last s2) as (Ei & El).
    rewrite Ei, El. exact Hs2. }
  destruct (Z.eqb f Z_FINISH).
  - pose proof (Hfb 1) as H1. revert H1. destruct (flush_block 1 s2) as [[b|] s3]; intros H1; exact H1.
  - destruct (negb (Z.eqb (ts_symnext (d_ts s2)) 0)); [|exact Hs2].
    pose proof (Hfb 0) as H1. revert H1. destruct (flush_block 0 s2) as [[b|] s3]; intros H1; exact H1.
Qed.
