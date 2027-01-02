(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dDrain —        D4d: deflate_slow / fast / rle / huff leave input only when the room is full.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - Section 1, the fill.  Over a light window invariant [LWl] (window_size = 2 * w_size, strstart and lookahead
      non-negative, strstart + lookahead <= window_size) and SwWin's [GeomOk], [fill_window] keeps [LWl] and the
      match length, moves bytes from the input to the lookahead one for one, and a fill that starts and ends short of
      MIN_LOOKAHEAD has used up the input (q5-emitter's SwDrain, on the light invariant).
    - Section 2, one trip: a trip that goes round again keeps [LW] and the function's match-length bound and lowers
      [MM] = |input| + lookahead; an early return either leaves no room or (at Z_NO_FLUSH) no input; a break leaves no
      input.  The bounds: slow, [matchlen <= lookahead + 1] or short; fast, [matchlen <= lookahead] or short.
    - Section 3, the loops (their fuel [MM + 2] never runs out), the tail, and [FnF] for the four functions:
      need_more with input left means no room; block_done means no input; at Z_FINISH anything but finish_done means
      no room. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank Core.ZL2.D4dTrip.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The light window invariant and the fill *)

Definition LWl (g : DeflGeom) (l : LSt) : Prop :=
  ls_windowsize l = 2 * dg_w_size g /\ 0 <= ls_strstart l /\ 0 <= ls_lookahead l
  /\ ls_strstart l + ls_lookahead l <= ls_windowsize l.

Lemma zlen_nil' : forall (l : list Z), zlen l = 0 -> l = [].
Proof. intros [|a r] H; [reflexivity | unfold zlen in H; cbn [length] in H; lia]. Qed.

Lemma rb_le : forall w n st, 0 <= n -> zlen (fst (read_buf w n st)) <= n.
Proof.
  intros w n st H. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (zlen (zs_in st))) as [L|L];
    [destruct (Z.eqb_spec n 0) | destruct (Z.eqb_spec (zlen (zs_in st)) 0)];
    cbn [fst]; unfold zlen in *; cbn [length]; try lia; rewrite length_map, length_firstn; lia.
Qed.

Lemma fwp_pre_spec : forall g l, GeomOk g -> LWl g l ->
  LWl g (fst (fwp_pre g l)) /\ ls_lookahead (fst (fwp_pre g l)) = ls_lookahead l
  /\ ls_matchlen (fst (fwp_pre g l)) = ls_matchlen l
  /\ snd (fwp_pre g l) = ls_windowsize (fst (fwp_pre g l)) - ls_lookahead (fst (fwp_pre g l))
                        - ls_strstart (fst (fwp_pre g l))
  /\ (ls_lookahead l < MIN_LOOKAHEAD -> 0 < snd (fwp_pre g l)).
Proof.
  intros g l Hg (W1 & W2 & W3 & W4).
  pose proof (go_ws_lo _ Hg) as G1. pose proof (go_ws_hi _ Hg) as G2. pose proof (go_maxd _ Hg) as G3.
  assert (Hm0 : u32 (ls_windowsize l - ls_lookahead l - ls_strstart l)
                = ls_windowsize l - ls_lookahead l - ls_strstart l)
    by (unfold u32; apply Z.mod_small; lia).
  unfold fwp_pre, fwp_slide. cbv zeta. rewrite Hm0. change MIN_LOOKAHEAD with 262.
  destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l)) as [Hs|Hs]; cbn [fst snd].
  - match goal with |- context [slide_hash g ?X] =>
      assert (SH : ls_windowsize (slide_hash g X) = ls_windowsize X /\ ls_strstart (slide_hash g X) = ls_strstart X
                   /\ ls_lookahead (slide_hash g X) = ls_lookahead X /\ ls_matchlen (slide_hash g X) = ls_matchlen X)
        by (repeat split; reflexivity);
      destruct SH as (SH1 & SH2 & SH3 & SH4); unfold LWl; rewrite SH1, SH2, SH3, SH4 end.
    destruct (Z.ltb _ _); kvs; repeat split; lia.
  - unfold LWl. repeat split; lia.
Qed.

Lemma fw_step_lw : forall g w l st b l' st', GeomOk g -> LWl g l -> fw_step g w l st = (b, l', st') ->
  LWl g l' /\ zlen (zs_in st') + ls_lookahead l' = zlen (zs_in st) + ls_lookahead l
  /\ ls_matchlen l' = ls_matchlen l
  /\ (b = true -> zs_in st = [])
  /\ (b = false -> ls_lookahead l < MIN_LOOKAHEAD -> zlen (zs_in st') < zlen (zs_in st)).
Proof.
  intros g w l st b l' st' Hg Hl E. rewrite fw_step_shape in E.
  destruct (fwp_pre_spec g l Hg Hl) as (P1 & P2 & P5 & P3 & P4).
  destruct (Z.eqb_spec (zlen (zs_in st)) 0) as [E0|E0].
  - injection E as <- <- <-. split; [exact P1|]. split; [lia|]. split; [exact P5|].
    split; [intros _; exact (zlen_nil' _ E0) | intros D; discriminate D].
  - injection E as <- <- <-.
    set (p := fwp_pre g l) in *.
    set (r := read_buf w (snd p) st).
    destruct (rb_len w (snd p) st) as (R1 & _). fold r in R1.
    pose proof (zlen_nn (fst r)) as Z0.
    destruct P1 as (Q1 & Q2 & Q3 & Q4).
    assert (Rle : zlen (fst r) <= snd p) by (unfold r; apply rb_le; lia).
    destruct (fw_seed_frame g (fwp_blit (fst r) (fst p))) as (_ & S1 & L1 & _ & _ & ML1 & _ & _ & _ & W1).
    assert (Fb : ls_lookahead (fwp_blit (fst r) (fst p)) = ls_lookahead (fst p) + zlen (fst r)
                 /\ ls_windowsize (fwp_blit (fst r) (fst p)) = ls_windowsize (fst p)
                 /\ ls_strstart (fwp_blit (fst r) (fst p)) = ls_strstart (fst p)
                 /\ ls_matchlen (fwp_blit (fst r) (fst p)) = ls_matchlen (fst p))
      by (unfold fwp_blit; kvs; repeat split; reflexivity).
    destruct Fb as (F1 & F2 & F3 & F4).
    split; [unfold LWl; rewrite L1, W1, S1, F1, F2, F3; repeat split; lia|].
    split; [rewrite L1, F1; lia|]. split; [rewrite ML1, F4; exact P5|].
    split; [intros D; discriminate D|].
    intros _ Hs. pose proof (P4 Hs) as Pp.
    assert (Hr1 : 1 <= zlen (fst r)).
    { unfold r, read_buf. cbv zeta. pose proof (zlen_nn (zs_in st)) as Zs.
      destruct (Z.ltb_spec (snd p) (zlen (zs_in st))) as [L|L];
        [destruct (Z.eqb_spec (snd p) 0) | destruct (Z.eqb_spec (zlen (zs_in st)) 0)]; cbn [fst]; try lia;
        unfold zlen in *; rewrite length_map, length_firstn; lia. }
    lia.
Qed.

Lemma fw_loop_lw : forall n g w l st, GeomOk g -> LWl g l ->
  LWl g (fst (fw_loop n g w l st))
  /\ zlen (zs_in (snd (fw_loop n g w l st))) + ls_lookahead (fst (fw_loop n g w l st)) = zlen (zs_in st) + ls_lookahead l
  /\ ls_matchlen (fst (fw_loop n g w l st)) = ls_matchlen l
  /\ (ls_lookahead l < MIN_LOOKAHEAD -> zlen (zs_in st) < Z.of_nat n ->
      ls_lookahead (fst (fw_loop n g w l st)) < MIN_LOOKAHEAD -> zs_in (snd (fw_loop n g w l st)) = []).
Proof.
  induction n as [|n IH]; intros g w l st Hg Hl; cbn [fw_loop].
  - cbn [fst snd]. split; [exact Hl|]. split; [lia|]. split; [reflexivity|].
    intros _ Hn _. pose proof (zlen_nn (zs_in st)). change (Z.of_nat 0) with 0 in Hn. lia.
  - destruct (fw_step g w l st) as [[b l1] st1] eqn:E.
    destruct (fw_step_lw g w l st b l1 st1 Hg Hl E) as (L1 & M1 & ML1 & B1 & D1).
    destruct b.
    + cbn [fst snd]. split; [exact L1|]. split; [exact M1|]. split; [exact ML1|]. intros _ _ _.
      pose proof (B1 eq_refl) as Ein.
      destruct (fw_step_K _ _ _ _ _ _ _ E) as (_ & N1 & _).
      rewrite Ein in N1. change (zlen (@nil Z)) with 0 in N1.
      apply zlen_nil'. pose proof (zlen_nn (zs_in st1)). lia.
    + cbn [fst snd].
      destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0)) eqn:Eg.
      * destruct (IH g w l1 st1 Hg L1) as (L2 & M2 & ML2 & D2).
        split; [exact L2|]. split; [lia|]. split; [rewrite ML2; exact ML1|]. intros Hs Hn Hs'.
        apply andb_prop in Eg. destruct Eg as (Eg1 & _). apply Z.ltb_lt in Eg1.
        pose proof (D1 eq_refl Hs) as Lt. apply D2; [exact Eg1 | rewrite Nat2Z.inj_succ in Hn; lia | exact Hs'].
      * cbn [fst snd]. split; [exact L1|]. split; [exact M1|]. split; [exact ML1|]. intros Hs Hn Hs'.
        apply andb_false_iff in Eg. destruct Eg as [Eg|Eg]; [apply Z.ltb_ge in Eg; lia|].
        apply negb_false_iff, Z.eqb_eq in Eg. exact (zlen_nil' _ Eg).
Qed.

Lemma fw_highwater_lw : forall g l, LWl g l -> LWl g (fw_highwater l)
  /\ ls_lookahead (fw_highwater l) = ls_lookahead l /\ ls_matchlen (fw_highwater l) = ls_matchlen l.
Proof.
  intros g l Hl. unfold fw_highwater. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    (split; [exact Hl|]); split; reflexivity.
Qed.

(** The invariant on a state, and the measure of its loops' fuel *)
Definition LW (s : DSt) : Prop := GeomOk (d_cfg s) /\ LWl (d_cfg s) (d_ls s).

Definition MM (s : DSt) : Z := zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s).

Lemma fill_lw : forall b s, LW s ->
  LW (fill_if b s) /\ MM (fill_if b s) = MM s
  /\ (b = true -> ls_lookahead (d_ls s) < MIN_LOOKAHEAD -> ls_lookahead (d_ls (fill_if b s)) < MIN_LOOKAHEAD ->
      zs_in (d_strm (fill_if b s)) = [])
  /\ ls_matchlen (d_ls (fill_if b s)) = ls_matchlen (d_ls s)
  /\ ls_lookahead (d_ls s) <= ls_lookahead (d_ls (fill_if b s)).
Proof.
  intros b s (Hg & Hl). destruct (fill_parts b s) as (_ & Fin & _).
  unfold fill_if in *. destruct b.
  - unfold fill_window in *. cbv zeta in *.
    set (n := (Z.to_nat (zlen (zs_in (d_strm s))) + 2)%nat) in *.
    destruct (fw_loop_lw n (d_cfg s) (d_wrap s) (d_ls s) (d_strm s) Hg Hl) as (L1 & M1 & ML1 & D1).
    destruct (fw_highwater_lw _ _ L1) as (L2 & E2 & ME2).
    unfold MM. cbn [d_ls d_strm d_cfg setD_ls setD_strm fst snd] in *.
    split; [split; [exact Hg | exact L2]|]. split; [rewrite E2; exact M1|].
    split; [intros _ Hs Hs'; rewrite E2 in Hs'; apply D1; [exact Hs | | exact Hs'] |].
    { unfold n. rewrite Nat2Z.inj_add, Z2Nat.id by apply zlen_nn. change (Z.of_nat 2) with 2. lia. }
    split; [rewrite ME2; exact ML1|]. rewrite E2. lia.
  - split; [split; assumption|]. split; [reflexivity|]. split; [intros D; discriminate D|].
    split; [reflexivity | lia].
Qed.

(** ** 2. One trip *)

Definition MLs (ml la : Z) : Prop := ml <= la + 1 \/ ml < MIN_MATCH.
Definition MLf (ml la : Z) : Prop := ml <= la \/ ml < MIN_MATCH.
Definition MLt (ml la : Z) : Prop := True.

Definition StepF (f : Z) (P : Z -> Z -> Prop) (m : Z) (r : DsStep) : Prop :=
  match r with
  | DsCont s' => LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')) /\ MM s' < m
  | DsRet _ s' => (zs_availout (d_strm s') = 0 \/ (f = Z_NO_FLUSH /\ zs_in (d_strm s') = []))
                  /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s'))
  | DsBreak s' => zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0
                  /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s'))
  end.

Lemma fp_cfg : forall s, d_cfg (flush_pending s) = d_cfg s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fbo_kw : forall k s, d_cfg (flush_block_only k s) = d_cfg s
  /\ d_ls (flush_block_only k s) = setL_blockstart (ls_strstart (d_ls s)) (d_ls s)
  /\ zs_in (d_strm (flush_block_only k s)) = zs_in (d_strm s).
Proof.
  intros k s. unfold flush_block_only. cbv zeta.
  match goal with |- context [flush_pending ?X] => set (u := X) end.
  destruct (fp_parts u) as (L & I & _). rewrite fp_cfg, L, I. unfold u.
  split; [reflexivity|]. split; reflexivity.
Qed.

Lemma fb_ret : forall k x bs s, flush_block k x = (Some bs, s) -> zs_availout (d_strm s) = 0.
Proof.
  intros k x bs s E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb_spec (zs_availout (d_strm (flush_block_only k x))) 0) as [Z0|Z0];
    [injection E as _ <-; exact Z0 | discriminate E].
Qed.

Lemma arm_f : forall f P m s3 (b : bool), LW s3 -> P (ls_matchlen (d_ls s3)) (ls_lookahead (d_ls s3)) -> MM s3 < m ->
  StepF f P m (if b then match flush_block 0 s3 with
                         | (Some bs, s4) => DsRet bs s4
                         | (None, s4) => DsCont s4
                         end
               else DsCont s3).
Proof.
  intros f P m s3 b L Pm Mm. destruct b; [|cbn [StepF]; split; [exact L|]; split; assumption].
  assert (K : forall s4, s4 = flush_block_only 0 s3 ->
              LW s4 /\ P (ls_matchlen (d_ls s4)) (ls_lookahead (d_ls s4)) /\ MM s4 < m).
  { intros s4 ->. destruct (fbo_kw 0 s3) as (C & Ls & I). unfold LW, LWl, MM in *. rewrite C, Ls, I. kvs. tauto. }
  destruct (flush_block 0 s3) as [[bs|] s4] eqn:Ef; cbn [StepF];
    destruct (fb_parts _ _ _ _ Ef) as (E4 & _); destruct (K s4 E4) as (K1 & K2 & K3).
  - split; [left; exact (fb_ret _ _ _ _ Ef)|]. split; assumption.
  - split; [exact K1|]. split; assumption.
Qed.

Lemma is_ml : forall g str l, ls_matchlen (snd (insert_string g str l)) = ls_matchlen l
  /\ ls_windowsize (snd (insert_string g str l)) = ls_windowsize l.
Proof. intros g str l. unfold insert_string. cbv zeta. cbn [snd]. split; reflexivity. Qed.

Lemma lm_le : forall g l cm, fst (longest_match g l cm) <= ls_lookahead l.
Proof.
  intros g l cm. unfold longest_match. cbn [fst].
  set (stf := lm_loop _ _ _).
  destruct (Z.leb (m_best stf) (ls_lookahead l)) eqn:E; [apply Z.leb_le in E; exact E | lia].
Qed.

Lemma ite_min_le : forall a b, (if Z.ltb a b then a else b) <= a.
Proof. intros a b. destruct (Z.ltb_spec a b); lia. Qed.

Lemma ds_insert_ws : forall f g mi l, ls_windowsize (ds_insert f g mi l) = ls_windowsize l.
Proof.
  induction f as [|f IH]; intros g mi l; cbn [ds_insert]; [reflexivity|]. cbv zeta.
  destruct (Z.eqb _ 0); [|rewrite IH]; destruct (Z.leb _ _); reflexivity.
Qed.

Lemma df_insert_ws : forall f g n l, ls_windowsize (df_insert f g n l) = ls_windowsize l.
Proof.
  induction f as [|f IH]; intros g n l; cbn [df_insert]; [reflexivity|]. cbv zeta.
  destruct (Z.eqb _ 0); [|rewrite IH]; reflexivity.
Qed.

(** *** deflate_slow *)

Lemma ds_pre_ml : forall p0, ls_windowsize (ds_pre p0) = ls_windowsize (d_ls p0)
  /\ ls_prevlen (ds_pre p0) = ls_matchlen (d_ls p0)
  /\ (ls_matchlen (ds_pre p0) <= ls_lookahead (d_ls p0) \/ ls_matchlen (ds_pre p0) < MIN_MATCH).
Proof.
  intros p0. unfold ds_pre. cbv zeta.
  set (ph := if Z.leb MIN_MATCH (ls_lookahead (d_ls p0))
             then insert_string (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0) else (NIL, d_ls p0)).
  assert (Hph : ls_windowsize (snd ph) = ls_windowsize (d_ls p0) /\ ls_matchlen (snd ph) = ls_matchlen (d_ls p0)
                /\ ls_lookahead (snd ph) = ls_lookahead (d_ls p0)).
  { unfold ph. destruct (Z.leb _ _); [|cbn [snd]; split; [reflexivity|]; split; reflexivity].
    destruct (is_ml (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (A & B).
    destruct (insert_string_parts (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (_ & C & _).
    split; [exact B|]. split; [exact A | exact C]. }
  clearbody ph. destruct Hph as (W0 & M0 & L0).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs;
    try (match goal with |- context [fst (longest_match ?G ?L ?H)] => pose proof (lm_le G L H) as LM; kvsh LM end);
    rewrite ?W0, ?M0, ?L0 in *; (split; [reflexivity|]); (split; [reflexivity|]);
    first [left; lia | right; change MIN_MATCH with 3; lia].
Qed.

Lemma ds_post_f : forall f p0 l2, LW p0 -> 1 <= ls_lookahead (d_ls p0) ->
  MLs (ls_matchlen (d_ls p0)) (ls_lookahead (d_ls p0)) ->
  KV (d_ls p0) l2 -> ls_windowsize l2 = ls_windowsize (d_ls p0) -> ls_prevlen l2 = ls_matchlen (d_ls p0) ->
  (ls_matchlen l2 <= ls_lookahead (d_ls p0) \/ ls_matchlen l2 < MIN_MATCH) ->
  StepF f MLs (MM p0) (ds_post f p0 l2).
Proof.
  intros f p0 l2 (Hg & W1 & W2 & W3 & W4) La Ml (K1 & K2 & K3 & K4) Kw Kp Km.
  unfold ds_post. cbv zeta.
  destruct ((Z.leb MIN_MATCH (ls_prevlen l2)) && (Z.leb (ls_matchlen l2) (ls_prevlen l2))) eqn:EA.
  - (* the previous match *)
    apply andb_prop in EA. destruct EA as (EA & _). apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    set (P := ls_prevlen l2) in *.
    assert (HP : P <= ls_lookahead (d_ls p0) + 1) by (unfold MLs in Ml; change MIN_MATCH with 3 in Ml; lia).
    match goal with |- context [ds_insert ?F ?G ?MI ?L3] =>
      assert (Hp3 : ls_prevlen L3 = Z.of_nat (S (Z.to_nat (P - 3))))
        by (kvs; rewrite Nat2Z.inj_succ, Z2Nat.id by lia; lia);
      destruct (ds_insert_parts (Z.to_nat (P - 3)) F G MI L3 Hp3 ltac:(kvs; lia)) as (I1 & I2 & _ & _);
      pose proof (ds_insert_ws F G MI L3) as I5;
      set (l4 := ds_insert F G MI L3) in * end.
    kvsh I1. kvsh I2. kvsh I5.
    apply arm_f.
    + unfold LW, LWl. kvs. rewrite I1, I2, I5. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
    + unfold MLs. kvs. right. change MIN_MATCH with 3. lia.
    + unfold MM. kvs. rewrite I2. rewrite ?K2. lia.
  - destruct (negb (Z.eqb (ls_matchavail l2) 0)) eqn:EB.
    + (* a literal held back by the lazy match *)
      match goal with |- context [setD_ts (snd ?TT) (setD_ls l2 p0)] => set (s3 := setD_ts (snd TT) (setD_ls l2 p0)) end.
      assert (H4 : forall s4, (s4 = flush_block_only 0 s3 \/ s4 = s3) ->
                LW (setD_ls (setL_lookahead (ls_lookahead (d_ls s4) - 1)
                              (setL_strstart (ls_strstart (d_ls s4) + 1) (d_ls s4))) s4)
                /\ MLs (ls_matchlen (d_ls s4)) (ls_lookahead (d_ls s4) - 1)
                /\ MM (setD_ls (setL_lookahead (ls_lookahead (d_ls s4) - 1)
                                 (setL_strstart (ls_strstart (d_ls s4) + 1) (d_ls s4))) s4) < MM p0).
      { intros s4 Hs4.
        assert (F4 : d_cfg s4 = d_cfg p0 /\ zs_in (d_strm s4) = zs_in (d_strm p0)
                     /\ ls_strstart (d_ls s4) = ls_strstart l2 /\ ls_lookahead (d_ls s4) = ls_lookahead l2
                     /\ ls_windowsize (d_ls s4) = ls_windowsize l2 /\ ls_matchlen (d_ls s4) = ls_matchlen l2).
        { destruct Hs4 as [-> | ->]; [destruct (fbo_kw 0 s3) as (C & Ls & I); rewrite C, Ls, I|];
            unfold s3; kvs; repeat split; reflexivity. }
        destruct F4 as (C4 & I4 & S4 & L4 & W4' & M4).
        unfold LW, LWl, MM, MLs. kvs. rewrite C4, I4, S4, L4, W4', M4. rewrite ?K1, ?K2, ?Kw.
        split; [split; [exact Hg|]; repeat split; lia|].
        change MIN_MATCH with 3 in *. split; lia. }
      match goal with |- context [if fst ?TT then flush_block_only 0 s3 else s3] => destruct (fst TT) end;
        (match goal with |- context [Z.eqb (zs_availout ?X) 0] => destruct (Z.eqb_spec (zs_availout X) 0) as [Z0|Z0] end);
        cbn [StepF];
        first [ (split; [left; exact Z0|]; destruct (H4 _ (or_introl eq_refl)) as (A4 & B4 & _);
                 split; [exact A4 | exact B4])
              | (split; [left; exact Z0|]; destruct (H4 _ (or_intror eq_refl)) as (A4 & B4 & _);
                 split; [exact A4 | exact B4])
              | exact (H4 _ (or_introl eq_refl)) | exact (H4 _ (or_intror eq_refl)) ].
    + (* the lazy match holds the byte back *)
      cbn [StepF]. unfold LW, LWl, MM, MLs. kvs. rewrite ?K1, ?K2, ?Kw.
      split; [split; [exact Hg|]; repeat split; lia|].
      change MIN_MATCH with 3 in *. split; lia.
Qed.

Lemma ds_body_f : forall f p0, LW p0 -> MLs (ls_matchlen (d_ls p0)) (ls_lookahead (d_ls p0)) ->
  1 <= ls_lookahead (d_ls p0) -> StepF f MLs (MM p0) (ds_body f p0).
Proof.
  intros f p0 L M La. rewrite ds_body_split.
  destruct (ds_pre_ml p0) as (A & B & C).
  exact (ds_post_f f p0 _ L La M (ds_pre_kv p0) A B C).
Qed.

Lemma ds_step_f : forall f s, LW s -> MLs (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  StepF f MLs (MM s) (ds_step f s).
Proof.
  intros f s Ls Ms. unfold ds_step.
  destruct (fill_lw (ds_need s) s Ls) as (L1 & M1 & D1 & ML1 & LA1).
  change (fill_if (ds_need s) s) with (ds_fill s) in *.
  assert (MF : MLs (ls_matchlen (d_ls (ds_fill s))) (ls_lookahead (d_ls (ds_fill s))))
    by (unfold MLs in *; rewrite ML1; lia).
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1.
  - cbn [StepF]. split; [|split; [exact L1 | exact MF]]. right.
    apply andb_prop in E1. destruct E1 as (E1 & Ef). apply andb_prop in E1.
    destruct E1 as (N1 & N2). apply Z.eqb_eq in Ef. split; [exact Ef|].
    pose proof N1 as N1'. pose proof N2 as N2'. unfold ds_need in N1', N2'. apply Z.ltb_lt in N1', N2'.
    exact (D1 N1 N1' N2').
  - destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E2.
    + cbn [StepF]. apply andb_prop in E2. destruct E2 as (N1 & Z2). apply Z.eqb_eq in Z2.
      pose proof N1 as N1'. unfold ds_need in N1'. apply Z.ltb_lt in N1'.
      split; [apply (D1 N1 N1'); rewrite Z2; change MIN_LOOKAHEAD with 262; lia|].
      split; [exact Z2|]. split; [exact L1 | exact MF].
    + assert (La : 1 <= ls_lookahead (d_ls (ds_fill s))).
      { destruct (ds_need s) eqn:N.
        - cbn [andb] in E2. apply Z.eqb_neq in E2. destruct L1 as (_ & _ & _ & W3 & _). lia.
        - unfold ds_fill. rewrite N. cbn [fill_if]. unfold ds_need in N. apply Z.ltb_ge in N.
          change MIN_LOOKAHEAD with 262 in N. lia. }
      rewrite <- M1. exact (ds_body_f f _ L1 MF La).
Qed.

(** *** deflate_fast *)

Lemma df_pre_ml : forall p0, MLf (ls_matchlen (d_ls p0)) (ls_lookahead (d_ls p0)) ->
  ls_windowsize (df_pre p0) = ls_windowsize (d_ls p0) /\ MLf (ls_matchlen (df_pre p0)) (ls_lookahead (d_ls p0)).
Proof.
  intros p0 Hm. unfold MLf in *. unfold df_pre. cbv zeta.
  set (ph := if Z.leb MIN_MATCH (ls_lookahead (d_ls p0))
             then insert_string (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0) else (NIL, d_ls p0)).
  assert (Hph : ls_windowsize (snd ph) = ls_windowsize (d_ls p0) /\ ls_matchlen (snd ph) = ls_matchlen (d_ls p0)
                /\ ls_lookahead (snd ph) = ls_lookahead (d_ls p0)).
  { unfold ph. destruct (Z.leb _ _); [|cbn [snd]; split; [reflexivity|]; split; reflexivity].
    destruct (is_ml (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (A & B).
    destruct (insert_string_parts (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (_ & C & _).
    split; [exact B|]. split; [exact A | exact C]. }
  clearbody ph. destruct Hph as (W0 & M0 & L0).
  destruct (_ && _); kvs.
  - split; [exact W0|]. left. pose proof (lm_le (d_cfg p0) (snd ph) (fst ph)) as LM. rewrite L0 in LM. exact LM.
  - split; [exact W0|]. rewrite M0. exact Hm.
Qed.

Lemma df_post_f : forall f p0 l1, LW p0 -> 1 <= ls_lookahead (d_ls p0) ->
  KV (d_ls p0) l1 -> ls_windowsize l1 = ls_windowsize (d_ls p0) ->
  MLf (ls_matchlen l1) (ls_lookahead (d_ls p0)) -> StepF f MLf (MM p0) (df_post f p0 l1).
Proof.
  intros f p0 l1 (Hg & W1 & W2 & W3 & W4) La (K1 & K2 & K3 & K4) Kw Km.
  unfold df_post. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_matchlen l1)) eqn:EA.
  - apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    assert (HM : ls_matchlen l1 <= ls_lookahead (d_ls p0)) by (unfold MLf in Km; change MIN_MATCH with 3 in Km; lia).
    match goal with |- context [if (Z.leb (ls_matchlen ?L2) (dg_max_lazy_match ?G)) && ?d then _ else _] =>
      destruct ((Z.leb (ls_matchlen L2) (dg_max_lazy_match G)) && d) end.
    + kvs.
      match goal with |- context [df_insert ?F ?G ?N ?L3] =>
        destruct (df_insert_parts (Z.to_nat (ls_matchlen l1 - 2)) F G N L3
                    ltac:(rewrite Nat2Z.inj_succ, Z2Nat.id by lia; lia) ltac:(lia)) as (I1 & I2 & _ & _);
        pose proof (df_insert_ws F G N L3) as I5;
        set (l3b := df_insert F G N L3) in * end.
      kvsh I1. kvsh I2. kvsh I5.
      apply arm_f.
      * unfold LW, LWl. kvs. rewrite I1, I2, I5. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
      * unfold MLf. kvs. right. change MIN_MATCH with 3. lia.
      * unfold MM. kvs. rewrite I2. rewrite ?K2. lia.
    + apply arm_f.
      * unfold LW, LWl. kvs. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
      * unfold MLf. kvs. right. change MIN_MATCH with 3. lia.
      * unfold MM. kvs. rewrite ?K2. lia.
  - apply Z.leb_gt in EA.
    apply arm_f.
    + unfold LW, LWl. kvs. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
    + unfold MLf. kvs. right. exact EA.
    + unfold MM. kvs. rewrite ?K2. lia.
Qed.

Lemma df_body_f : forall f p0, LW p0 -> MLf (ls_matchlen (d_ls p0)) (ls_lookahead (d_ls p0)) ->
  1 <= ls_lookahead (d_ls p0) -> StepF f MLf (MM p0) (df_body f p0).
Proof.
  intros f p0 L M La. rewrite df_body_split.
  destruct (df_pre_ml p0 M) as (A & C).
  exact (df_post_f f p0 _ L La (df_pre_kv p0) A C).
Qed.

Lemma df_step_f : forall f s, LW s -> MLf (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  StepF f MLf (MM s) (df_step f s).
Proof.
  intros f s Ls Ms. unfold df_step.
  destruct (fill_lw (ds_need s) s Ls) as (L1 & M1 & D1 & ML1 & LA1).
  change (fill_if (ds_need s) s) with (ds_fill s) in *.
  assert (MF : MLf (ls_matchlen (d_ls (ds_fill s))) (ls_lookahead (d_ls (ds_fill s))))
    by (unfold MLf in *; rewrite ML1; lia).
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1.
  - cbn [StepF]. split; [|split; [exact L1 | exact MF]]. right.
    apply andb_prop in E1. destruct E1 as (E1 & Ef). apply andb_prop in E1.
    destruct E1 as (N1 & N2). apply Z.eqb_eq in Ef. split; [exact Ef|].
    pose proof N1 as N1'. pose proof N2 as N2'. unfold ds_need in N1', N2'. apply Z.ltb_lt in N1', N2'.
    exact (D1 N1 N1' N2').
  - destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E2.
    + cbn [StepF]. apply andb_prop in E2. destruct E2 as (N1 & Z2). apply Z.eqb_eq in Z2.
      pose proof N1 as N1'. unfold ds_need in N1'. apply Z.ltb_lt in N1'.
      split; [apply (D1 N1 N1'); rewrite Z2; change MIN_LOOKAHEAD with 262; lia|].
      split; [exact Z2|]. split; [exact L1 | exact MF].
    + assert (La : 1 <= ls_lookahead (d_ls (ds_fill s))).
      { destruct (ds_need s) eqn:N.
        - cbn [andb] in E2. apply Z.eqb_neq in E2. destruct L1 as (_ & _ & _ & W3 & _). lia.
        - unfold ds_fill. rewrite N. cbn [fill_if]. unfold ds_need in N. apply Z.ltb_ge in N.
          change MIN_LOOKAHEAD with 262 in N. lia. }
      rewrite <- M1. exact (df_body_f f _ L1 MF La).
Qed.

(** *** deflate_rle and deflate_huff *)

Lemma dr_pre_ml : forall p0, ls_windowsize (dr_pre p0) = ls_windowsize (d_ls p0)
  /\ (ls_matchlen (dr_pre p0) <= ls_lookahead (d_ls p0) \/ ls_matchlen (dr_pre p0) = 0).
Proof.
  intros p0. unfold dr_pre. cbv zeta.
  match goal with |- context [if ?c1 then (if ?c2 then _ else _) else _] => destruct c1; [destruct c2|] end;
    kvs; (split; [reflexivity|]); first [right; reflexivity | left; apply ite_min_le].
Qed.

(** A match-length bound rle and huff keep: any short match holds, and more lookahead keeps it *)
Definition PGood (P : Z -> Z -> Prop) : Prop :=
  (forall ml la, 0 <= la -> ml < MIN_MATCH -> P ml la) /\ (forall ml la la', la <= la' -> P ml la -> P ml la').

Lemma pgood_mls : PGood MLs.
Proof. split; unfold MLs; intros; lia. Qed.

Lemma pgood_mlf : PGood MLf.
Proof. split; unfold MLf; intros; lia. Qed.

Lemma dr_post_f : forall P f p0 l1, PGood P -> LW p0 -> 1 <= ls_lookahead (d_ls p0) ->
  KV (d_ls p0) l1 -> ls_windowsize l1 = ls_windowsize (d_ls p0) ->
  (ls_matchlen l1 <= ls_lookahead (d_ls p0) \/ ls_matchlen l1 = 0) -> StepF f P (MM p0) (dr_post f p0 l1).
Proof.
  intros P f p0 l1 (HPs & HPm) (Hg & W1 & W2 & W3 & W4) La (K1 & K2 & K3 & K4) Kw Km.
  unfold dr_post. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_matchlen l1)) eqn:EA.
  - apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    assert (HM : ls_matchlen l1 <= ls_lookahead (d_ls p0)) by lia.
    apply arm_f.
    + unfold LW, LWl. kvs. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
    + kvs. apply HPs; [rewrite ?K2; lia | change MIN_MATCH with 3; lia].
    + unfold MM. kvs. rewrite ?K2. lia.
  - apply Z.leb_gt in EA. apply arm_f.
    + unfold LW, LWl. kvs. rewrite ?K1, ?K2, ?Kw. split; [exact Hg|]. repeat split; lia.
    + kvs. apply HPs; [rewrite ?K2; lia | exact EA].
    + unfold MM. kvs. rewrite ?K2. lia.
Qed.

Lemma dr_body_f : forall P f p0, PGood P -> LW p0 -> 1 <= ls_lookahead (d_ls p0) -> StepF f P (MM p0) (dr_body f p0).
Proof.
  intros P f p0 HP L La. rewrite dr_body_split.
  destruct (dr_pre_ml p0) as (A & C).
  exact (dr_post_f P f p0 _ HP L La (dr_pre_kv p0) A C).
Qed.

Lemma dh_body_f : forall P f p0, PGood P -> LW p0 -> 1 <= ls_lookahead (d_ls p0) -> StepF f P (MM p0) (dh_body f p0).
Proof.
  intros P f p0 (HPs & HPm) (Hg & W1 & W2 & W3 & W4) La. unfold dh_body. cbv zeta.
  apply arm_f.
  - unfold LW, LWl. kvs. split; [exact Hg|]. repeat split; lia.
  - kvs. apply HPs; [lia | change MIN_MATCH with 3; lia].
  - unfold MM. kvs. lia.
Qed.

Lemma dr_step_f : forall P f s, PGood P -> LW s -> P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  StepF f P (MM s) (dr_step f s).
Proof.
  intros P f s HP Ls Ps. unfold dr_step.
  destruct (fill_lw (dr_need s) s Ls) as (L1 & M1 & D1 & ML1 & LA1).
  change (fill_if (dr_need s) s) with (dr_fill s) in *.
  assert (MF : P (ls_matchlen (d_ls (dr_fill s))) (ls_lookahead (d_ls (dr_fill s))))
    by (rewrite ML1; exact (proj2 HP _ _ _ LA1 Ps)).
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1.
  - cbn [StepF]. split; [|split; [exact L1 | exact MF]]. right.
    apply andb_prop in E1. destruct E1 as (E1 & Ef). apply andb_prop in E1.
    destruct E1 as (N1 & N2). apply Z.eqb_eq in Ef. split; [exact Ef|].
    pose proof N1 as N1'. pose proof N2 as N2'. unfold dr_need in N1', N2'. apply Z.leb_le in N1', N2'.
    change MAX_MATCH with 258 in N1', N2'.
    apply (D1 N1); change MIN_LOOKAHEAD with 262; lia.
  - destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)) eqn:E2.
    + cbn [StepF]. apply andb_prop in E2. destruct E2 as (N1 & Z2). apply Z.eqb_eq in Z2.
      pose proof N1 as N1'. unfold dr_need in N1'. apply Z.leb_le in N1'. change MAX_MATCH with 258 in N1'.
      split; [apply (D1 N1); change MIN_LOOKAHEAD with 262; [lia | rewrite Z2; lia]|].
      split; [exact Z2|]. split; [exact L1 | exact MF].
    + assert (La : 1 <= ls_lookahead (d_ls (dr_fill s))).
      { destruct (dr_need s) eqn:N.
        - cbn [andb] in E2. apply Z.eqb_neq in E2. destruct L1 as (_ & _ & _ & W3 & _). lia.
        - unfold dr_fill. rewrite N. cbn [fill_if]. unfold dr_need in N. apply Z.leb_gt in N.
          change MAX_MATCH with 258 in N. lia. }
      rewrite <- M1. exact (dr_body_f P f _ HP L1 La).
Qed.

Lemma dh_step_f : forall P f s, PGood P -> LW s -> P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  StepF f P (MM s) (dh_step f s).
Proof.
  intros P f s HP Ls Ps. unfold dh_step.
  destruct (fill_lw (dh_need s) s Ls) as (L1 & M1 & D1 & ML1 & LA1).
  change (fill_if (dh_need s) s) with (dh_fill s) in *.
  assert (MF : P (ls_matchlen (d_ls (dh_fill s))) (ls_lookahead (d_ls (dh_fill s))))
    by (rewrite ML1; exact (proj2 HP _ _ _ LA1 Ps)).
  destruct ((dh_need s) && (dh_need (dh_fill s))) eqn:E1.
  - apply andb_prop in E1. destruct E1 as (N1 & N2).
    pose proof N1 as N1'. pose proof N2 as N2'. unfold dh_need in N1', N2'. apply Z.eqb_eq in N1', N2'.
    assert (I0 : zs_in (d_strm (dh_fill s)) = []) by (apply (D1 N1); change MIN_LOOKAHEAD with 262; lia).
    destruct (Z.eqb_spec f Z_NO_FLUSH) as [Ef|Ef]; cbn [StepF].
    + split; [right; split; [exact Ef | exact I0]|]. split; [exact L1 | exact MF].
    + split; [exact I0|]. split; [exact N2'|]. split; [exact L1 | exact MF].
  - assert (La : 1 <= ls_lookahead (d_ls (dh_fill s))).
    { destruct (dh_need s) eqn:N.
      - cbn [andb] in E1. unfold dh_need in E1. apply Z.eqb_neq in E1. destruct L1 as (_ & _ & _ & W3 & _). lia.
      - unfold dh_fill. rewrite N. cbn [fill_if]. unfold dh_need in N. apply Z.eqb_neq in N.
        destruct Ls as (_ & _ & _ & W3 & _). lia. }
    rewrite <- M1. exact (dh_body_f P f _ HP L1 La).
Qed.

(** ** 3. The loops, the tail, the four functions *)

Definition LoopF (f : Z) (P : Z -> Z -> Prop) (o : option BlockState) (s' : DSt) : Prop :=
  (forall bs, o = Some bs -> zs_availout (d_strm s') = 0 \/ (f = Z_NO_FLUSH /\ zs_in (d_strm s') = []))
  /\ (o = None -> zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0)
  /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).

Lemma mm_nn : forall s, LW s -> 0 <= MM s.
Proof. intros s (_ & _ & _ & W3 & _). unfold MM. pose proof (zlen_nn (zs_in (d_strm s))). lia. Qed.

Lemma loopf_ret : forall f P bs s, StepF f P 0 (DsRet bs s) -> LoopF f P (Some bs) s.
Proof.
  intros f P bs s (H & L & M). split; [intros b _; exact H|]. split; [intros D; discriminate D|]. split; assumption.
Qed.

Lemma loopf_brk : forall f P s, StepF f P 0 (DsBreak s) -> LoopF f P None s.
Proof.
  intros f P s (I & Z0 & L & M). split; [intros b Hb; discriminate Hb|]. split; [intros _; split; assumption|].
  split; assumption.
Qed.

Lemma ds_loop_f : forall n f s o s', ds_loop n f s = (o, s') -> LW s ->
  MLs (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) -> MM s < Z.of_nat n -> LoopF f MLs o s'.
Proof.
  induction n as [|n IH]; intros f s o s' E Ls Ms Hn.
  - exfalso. pose proof (mm_nn s Ls). change (Z.of_nat 0) with 0 in Hn. lia.
  - cbn [ds_loop] in E. pose proof (ds_step_f f s Ls Ms) as H.
    destruct (ds_step f s) as [s1 | bs1 s1 | s1].
    + cbn [StepF] in H. destruct H as (L1 & M1 & D1). apply (IH f s1 o s' E L1 M1). rewrite Nat2Z.inj_succ in Hn. lia.
    + injection E as <- <-. exact (loopf_ret f MLs bs1 s1 H).
    + injection E as <- <-. exact (loopf_brk f MLs s1 H).
Qed.

Lemma df_loop_f : forall n f s o s', df_loop n f s = (o, s') -> LW s ->
  MLf (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) -> MM s < Z.of_nat n -> LoopF f MLf o s'.
Proof.
  induction n as [|n IH]; intros f s o s' E Ls Ms Hn.
  - exfalso. pose proof (mm_nn s Ls). change (Z.of_nat 0) with 0 in Hn. lia.
  - cbn [df_loop] in E. pose proof (df_step_f f s Ls Ms) as H.
    destruct (df_step f s) as [s1 | bs1 s1 | s1].
    + cbn [StepF] in H. destruct H as (L1 & M1 & D1). apply (IH f s1 o s' E L1 M1). rewrite Nat2Z.inj_succ in Hn. lia.
    + injection E as <- <-. exact (loopf_ret f MLf bs1 s1 H).
    + injection E as <- <-. exact (loopf_brk f MLf s1 H).
Qed.

Lemma dr_loop_f : forall P n f s o s', PGood P -> dr_loop n f s = (o, s') -> LW s ->
  P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) -> MM s < Z.of_nat n -> LoopF f P o s'.
Proof.
  intros P n. induction n as [|n IH]; intros f s o s' HP E Ls Ps Hn.
  - exfalso. pose proof (mm_nn s Ls). change (Z.of_nat 0) with 0 in Hn. lia.
  - cbn [dr_loop] in E. pose proof (dr_step_f P f s HP Ls Ps) as H.
    destruct (dr_step f s) as [s1 | bs1 s1 | s1].
    + cbn [StepF] in H. destruct H as (L1 & M1 & D1). apply (IH f s1 o s' HP E L1 M1). rewrite Nat2Z.inj_succ in Hn. lia.
    + injection E as <- <-. exact (loopf_ret f P bs1 s1 H).
    + injection E as <- <-. exact (loopf_brk f P s1 H).
Qed.

Lemma dh_loop_f : forall P n f s o s', PGood P -> dh_loop n f s = (o, s') -> LW s ->
  P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) -> MM s < Z.of_nat n -> LoopF f P o s'.
Proof.
  intros P n. induction n as [|n IH]; intros f s o s' HP E Ls Ps Hn.
  - exfalso. pose proof (mm_nn s Ls). change (Z.of_nat 0) with 0 in Hn. lia.
  - cbn [dh_loop] in E. pose proof (dh_step_f P f s HP Ls Ps) as H.
    destruct (dh_step f s) as [s1 | bs1 s1 | s1].
    + cbn [StepF] in H. destruct H as (L1 & M1 & D1). apply (IH f s1 o s' HP E L1 M1). rewrite Nat2Z.inj_succ in Hn. lia.
    + injection E as <- <-. exact (loopf_ret f P bs1 s1 H).
    + injection E as <- <-. exact (loopf_brk f P s1 H).
Qed.

Lemma fuel_mm : forall s, LW s -> MM s < Z.of_nat (ds_fuel s).
Proof.
  intros s Ls. pose proof (mm_nn s Ls). unfold ds_fuel. unfold MM in *.
  rewrite Nat2Z.inj_add, Z2Nat.id by lia. change (Z.of_nat 2) with 2. lia.
Qed.

(** The window fields the invariant reads, kept *)
Definition KW (a b : DSt) : Prop :=
  d_cfg b = d_cfg a /\ ls_strstart (d_ls b) = ls_strstart (d_ls a) /\ ls_lookahead (d_ls b) = ls_lookahead (d_ls a)
  /\ ls_windowsize (d_ls b) = ls_windowsize (d_ls a) /\ ls_matchlen (d_ls b) = ls_matchlen (d_ls a).

Lemma kw_lw : forall P a b, KW a b -> LW a -> P (ls_matchlen (d_ls a)) (ls_lookahead (d_ls a)) ->
  LW b /\ P (ls_matchlen (d_ls b)) (ls_lookahead (d_ls b)).
Proof.
  intros P a b (C & S & L & W & M) La Pa. unfold LW, LWl in *. rewrite C, S, L, W, M. split; [exact La | exact Pa].
Qed.

Lemma kw_trans : forall a b c, KW a b -> KW b c -> KW a c.
Proof. intros a b c (C1 & S1 & L1 & W1 & M1) (C2 & S2 & L2 & W2 & M2). repeat split; congruence. Qed.

Lemma kw_fbo : forall k s, KW s (flush_block_only k s).
Proof. intros k s. destruct (fbo_kw k s) as (C & Ls & _). unfold KW. rewrite C, Ls. kvs. repeat split; reflexivity. Qed.

Lemma kw_tail_s2 : forall e i s, KW s (tail_s2 e i s).
Proof. intros e i s. unfold tail_s2, KW. cbv zeta. destruct (_ && _); kvs; repeat split; reflexivity. Qed.

Lemma ds_tail_f : forall f e i s bs s', ds_tail f e i s = (bs, s') -> zs_in (d_strm s) = [] ->
  zs_in (d_strm s') = [] /\ (f = Z_FINISH -> bs = FinishDone \/ zs_availout (d_strm s') = 0)
  /\ (f <> Z_FINISH -> bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0)) /\ KW s s'.
Proof.
  intros f e i s bs s' E Hin. rewrite ds_tail_split in E.
  assert (I2 : zs_in (d_strm (tail_s2 e i s)) = zs_in (d_strm s))
    by (unfold tail_s2; cbv zeta; destruct (_ && _); reflexivity).
  assert (Ifb : forall k, zs_in (d_strm (flush_block_only k (tail_s2 e i s))) = [])
    by (intros k; destruct (fbo_kw k (tail_s2 e i s)) as (_ & _ & I); rewrite I, I2; exact Hin).
  assert (Kfb : forall k, KW s (flush_block_only k (tail_s2 e i s)))
    by (intros k; exact (kw_trans _ _ _ (kw_tail_s2 e i s) (kw_fbo k _))).
  destruct (Z.eqb_spec f Z_FINISH) as [EF|EF].
  - destruct (flush_block 1 (tail_s2 e i s)) as [[b|] s3] eqn:Ef; injection E as <- <-;
      pose proof (fb_parts _ _ _ _ Ef) as (E3 & _).
    + pose proof (fb_ret _ _ _ _ Ef) as A. split; [rewrite E3; apply Ifb|].
      split; [intros _; right; exact A|]. split; [intros N; exfalso; exact (N EF)|]. rewrite E3; apply Kfb.
    + split; [rewrite E3; apply Ifb|]. split; [intros _; left; reflexivity|].
      split; [intros N; exfalso; exact (N EF)|]. rewrite E3; apply Kfb.
  - destruct (negb _) eqn:En.
    + destruct (flush_block 0 (tail_s2 e i s)) as [[b|] s3] eqn:Ef; injection E as <- <-;
        pose proof (fb_parts _ _ _ _ Ef) as (E3 & Hb).
      * pose proof (fb_ret _ _ _ _ Ef) as A. split; [rewrite E3; apply Ifb|].
        split; [intros F; exfalso; exact (EF F)|]. split; [|rewrite E3; apply Kfb]. intros _. right.
        destruct Hb as [Hb|Hb]; [injection Hb as Hb; split; [exact Hb | exact A] | discriminate Hb].
      * split; [rewrite E3; apply Ifb|]. split; [intros F; exfalso; exact (EF F)|].
        split; [intros _; left; reflexivity | rewrite E3; apply Kfb].
    + injection E as <- <-. split; [rewrite I2; exact Hin|].
      split; [intros F; exfalso; exact (EF F)|]. split; [intros _; left; reflexivity | apply kw_tail_s2].
Qed.

(** What the harness's call layer needs of a compression function *)
Definition FnF (f : Z) (bs : BlockState) (s' : DSt) : Prop :=
  (bs = NeedMore -> zs_in (d_strm s') <> [] -> zs_availout (d_strm s') = 0)
  /\ (bs = BlockDone -> zs_in (d_strm s') = [])
  /\ (f = Z_FINISH -> bs = FinishDone \/ zs_availout (d_strm s') = 0)
  /\ (bs = FinishStarted \/ bs = FinishDone -> f = Z_FINISH /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0).

Lemma fnf_of : forall f P o s1 e i bs s', LoopF f P o s1 -> (forall b, o = Some b -> b = NeedMore) ->
  (match o with Some b => (b, s1) | None => ds_tail f e i s1 end) = (bs, s') ->
  FnF f bs s' /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).
Proof.
  intros f P o s1 e i bs s' (H1 & H2 & L1 & P1) H3 E. destruct o as [b|].
  - injection E as <- <-. pose proof (H3 b eq_refl) as ->. split; [|split; assumption].
    destruct (H1 _ eq_refl) as [A | (Fn & I)].
    + split; [intros _ _; exact A|]. split; [intros D; discriminate D|]. split; [intros _; right; exact A|].
      intros [D|D]; discriminate D.
    + split; [intros _ N; exfalso; exact (N I)|]. split; [intros D; discriminate D|].
      split; [intros Ff; exfalso; rewrite Fn in Ff; discriminate Ff|]. intros [D|D]; discriminate D.
  - destruct (H2 eq_refl) as (I1 & Z1).
    destruct (ds_tail_f _ _ _ _ _ _ E I1) as (I & F & B & K).
    destruct (kw_lw P _ _ K L1 P1) as (L' & P').
    split; [|split; assumption].
    split; [intros _ N; exfalso; exact (N I)|]. split; [intros _; exact I|]. split; [exact F|].
    intros Hb. destruct (Z.eqb_spec f Z_FINISH) as [Ef|N].
    + split; [exact Ef|]. split; [exact I|]. destruct K as (_ & _ & KL & _). rewrite KL. exact Z1.
    + exfalso. destruct (B N) as [-> | (-> & _)]; destruct Hb as [D|D]; discriminate D.
Qed.

Theorem deflate_slow_f : forall f s bs s', LW s -> MLs (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  deflate_slow f s = (bs, s') -> FnF f bs s' /\ LW s' /\ MLs (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).
Proof.
  intros f s bs s' Ls Ms E. unfold deflate_slow in E.
  destruct (ds_loop (ds_fuel s) f s) as [o s1] eqn:El.
  pose proof (ds_loop_f _ _ _ _ _ El Ls Ms (fuel_mm s Ls)) as H.
  destruct (ds_loop_nf _ _ _ _ _ El) as (H3 & _).
  exact (fnf_of f MLs o s1 true true bs s' H H3 E).
Qed.

Theorem deflate_fast_f : forall f s bs s', LW s -> MLf (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  deflate_fast f s = (bs, s') -> FnF f bs s' /\ LW s' /\ MLf (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).
Proof.
  intros f s bs s' Ls Ms E. unfold deflate_fast in E.
  destruct (df_loop (ds_fuel s) f s) as [o s1] eqn:El.
  pose proof (df_loop_f _ _ _ _ _ El Ls Ms (fuel_mm s Ls)) as H.
  destruct (df_loop_nf _ _ _ _ _ El) as (H3 & _).
  exact (fnf_of f MLf o s1 false true bs s' H H3 E).
Qed.

Theorem deflate_rle_f : forall P f s bs s', PGood P -> LW s -> P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  deflate_rle f s = (bs, s') -> FnF f bs s' /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).
Proof.
  intros P f s bs s' HP Ls Ps E. unfold deflate_rle in E.
  destruct (dr_loop (ds_fuel s) f s) as [o s1] eqn:El.
  pose proof (dr_loop_f P _ _ _ _ _ HP El Ls Ps (fuel_mm s Ls)) as H.
  destruct (dr_loop_nf _ _ _ _ _ El) as (H3 & _).
  exact (fnf_of f P o s1 false false bs s' H H3 E).
Qed.

Theorem deflate_huff_f : forall P f s bs s', PGood P -> LW s -> P (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)) ->
  deflate_huff f s = (bs, s') -> FnF f bs s' /\ LW s' /\ P (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')).
Proof.
  intros P f s bs s' HP Ls Ps E. unfold deflate_huff in E.
  destruct (dh_loop (ds_fuel s) f s) as [o s1] eqn:El.
  pose proof (dh_loop_f P _ _ _ _ _ HP El Ls Ps (fuel_mm s Ls)) as H.
  destruct (dh_loop_nf _ _ _ _ _ El) as (H3 & _).
  exact (fnf_of f P o s1 false false bs s' H H3 E).
Qed.
