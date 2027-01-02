(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * SwPend — [fill_window] with PENDING inserts: the first fill of a call drains [insert] (            ,           ;
                  's form of        item 4: [ins_view] + [pend_ok]; for M1's keep, M2's markers, M3's Z_BLOCK flush
      and the stored mode)

    Between calls RT may hold [insert = k > 0]: the tail of deflate_fast / deflate_slow sets [insert := min(strstart,
    2)], and deflate_stored grows it.  The hash then lacks the k positions below [strstart]; the next [fill_window]
    re-inserts them ([fw_seed] / [fw_insert]) once [lookahead + insert >= MIN_MATCH].  DsInv's chain clause demands
    [insert = 0], so the between-call form reads it at the VIEW with [insert := 0] and adds [pend_ok]:
    [0 <= insert <= strstart], and every inserted position lies below the pending ones.

    - [insert_any]: one INSERT_STRING at a position above every inserted one keeps ChainInv, live (SwChain's
      [insert_inv]) or dead (at or below the recycling floor: nothing reads its prev slot).
    - [fw_insert_pend]: the insert loop.
    - [pendcl_blit_seed], [pendcl_slide], [pendcl_highwater], [fw_step_pend], [fw_loop_pend],
      [fill_window_pend]: SwChain's fill, step by step, at the pending form [PendCl].
    - [fill_pend]: SwInv's [dsinv_fill] at the view: [DsInv .. (ins_view s) /\ pend_ok Ins s] survives [fill_if b];
      [ins_view_id]: once [insert = 0] the view is the state.

    TRUST BOUNDARY: pure Gallina. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv.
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
(** ** 0. The form                                                             *)
(* ========================================================================== *)

Definition ins_view (t : DSt) : DSt := setD_ls (setL_insert 0 (d_ls t)) t.

Definition pend_ok (Ins : Z -> Prop) (t : DSt) : Prop :=
  0 <= ls_insert (d_ls t) <= ls_strstart (d_ls t)
  /\ forall p, Ins p -> p < ls_strstart (d_ls t) - ls_insert (d_ls t).

(** The chain-level form. *)
Definition PendCl (g : DeflGeom) (Ins : Z -> Prop) (l : LSt) : Prop :=
  ChainCl g Ins (setL_insert 0 l)
  /\ 0 <= ls_insert l <= ls_strstart l
  /\ (forall p, Ins p -> p < ls_strstart l - ls_insert l).

Lemma setL_insert_eta : forall l, ls_insert l = 0 -> setL_insert 0 l = l.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Lemma ins_view_id : forall t, ls_insert (d_ls t) = 0 -> ins_view t = t.
Proof. intros [c st lf w ts l sm] H. unfold ins_view. cbn in *. rewrite setL_insert_eta by exact H. reflexivity. Qed.

Lemma wininv_ins : forall g slid l st v, WinInv g slid l st -> WinInv g slid (setL_insert v l) st.
Proof. intros g slid l st v H. destruct H. constructor; assumption. Qed.

Lemma wininv_unins : forall g slid l st v, WinInv g slid (setL_insert v l) st -> WinInv g slid l st.
Proof. intros g slid l st v H. destruct H. constructor; assumption. Qed.

(* ========================================================================== *)
(** ** 1. One insert above every inserted position                            *)
(* ========================================================================== *)

(** At or below the recycling floor: the slot it overwrites belongs to no live inserted position (every inserted one is
    below it, hence dead too), and nothing reads a dead position's own prev or hash. *)
Lemma insert_dead_inv : forall g wbits hbits w P Hd ss la Ins str hh,
  GeomOk2 g wbits hbits ->
  ChainInv g w P Hd ss la Ins ->
  (forall p, Ins p -> p < str) ->
  0 <= str <= flr g ss -> str <= ss -> str + 3 <= ss + la -> str < 65536 -> 0 <= ss ->
  0 <= hh < dg_hash_size g ->
  ChainInv g w (zset P (idx g str) (Hd hh)) (zset Hd hh (u16 str)) ss la (fun p => Ins p \/ p = str).
Proof.
  intros g wbits hbits w P Hd ss la Ins str hh Hg IV Hlt Hdead Hhi Hfill Hu Hss Hhh.
  destruct IV as [L1 L2 L3 L4 L5 L6 L7].
  assert (Hus : u16 str = str) by (apply u16_id; lia).
  assert (Hhd : Hd hh <= ss).
  { destruct (L4 hh Hhh) as [E|[_ Hle]]; [rewrite E; unfold NIL; lia | exact Hle]. }
  constructor.
  - intros p [Hp|Hp]; [exact (L1 p Hp) | lia].
  - intros p [Hp|Hp]; [exact (L2 p Hp) | lia].
  - intros p [Hp|Hp]; [exact (L3 p Hp) | lia].
  - intros h Hh. destruct (Z.eq_dec h hh) as [->|Hne].
    + rewrite zset_same, Hus. right. split; [right; reflexivity | lia].
    + rewrite zset_other by assumption.
      destruct (L4 h Hh) as [E|[HI Hle]]; [left; exact E | right; split; [left; exact HI | exact Hle]].
  - intros h Hh Hgt. destruct (Z.eq_dec h hh) as [->|Hne].
    + rewrite zset_same, Hus in Hgt. lia.
    + rewrite zset_other in Hgt by assumption. rewrite zset_other by assumption. exact (L5 h Hh Hgt).
  - intros p [Hp|Hp] Hplo Hphi Hgt.
    + exfalso. pose proof (Hlt p Hp). lia.
    + subst p. lia.
  - intros p [Hp|Hp].
    + destruct (Z.eq_dec (idx g p) (idx g str)) as [E|E].
      * rewrite E, zset_same. exact Hhd.
      * rewrite zset_other by exact E. exact (L7 p Hp).
    + subst p. rewrite zset_same. exact Hhd.
Qed.

Lemma insert_any : forall g wbits hbits w P Hd ss la Ins str insh,
  GeomOk2 g wbits hbits ->
  ChainInv g w P Hd ss la Ins ->
  (forall p, Ins p -> p < str) ->
  0 <= str <= ss -> str + 3 <= ss + la -> str < 65536 ->
  update_hash g insh (w (str + 2)) = h3 g w str ->
  let hh := update_hash g insh (w (str + 2)) in
  ChainInv g w (zset P (idx g str) (Hd hh)) (zset Hd hh (u16 str)) ss la (fun p => Ins p \/ p = str).
Proof.
  intros g wbits hbits w P Hd ss la Ins str insh Hg IV Hlt Hstr Hfill Hu Hsync hh.
  assert (Hhh : 0 <= hh < dg_hash_size g)
    by (apply (hash_range g hbits (g2_hb0 _ _ _ Hg) (g2_hs _ _ _ Hg) (g2_hm _ _ _ Hg))).
  destruct (Z_lt_le_dec (flr g ss) str) as [Hlive|Hdead].
  - assert (Hfresh : forall h, 0 <= h < dg_hash_size g -> Hd h < str).
    { intros h Hh. pose proof IV as [_ _ _ L4 _ _ _].
      destruct (L4 h Hh) as [E|[HI _]].
      - rewrite E. unfold NIL. unfold flr in Hlive. lia.
      - exact (Hlt _ HI). }
    eapply (insert_inv g wbits hbits);
      first [ exact IV | exact Hfresh | exact Hsync
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ].
  - exact (insert_dead_inv g wbits hbits w P Hd ss la Ins str hh Hg IV Hlt
             ltac:(split; [lia | exact Hdead]) ltac:(lia) Hfill Hu ltac:(lia) Hhh).
Qed.

(* ========================================================================== *)
(** ** 2. The insert loop                                                      *)
(* ========================================================================== *)

Lemma fw_insert_pend : forall f g wbits hbits l Ins str,
  GeomOk2 g wbits hbits ->
  ChainInv g (ls_window l) (ls_prev l) (ls_head l) (ls_strstart l) (ls_lookahead l) Ins ->
  (forall p, Ins p -> p < str) ->
  str = ls_strstart l - ls_insert l ->
  0 <= ls_insert l -> 0 <= str ->
  ls_strstart l + ls_lookahead l <= 65536 ->
  (ls_insert l <> 0 -> str + 3 <= ls_strstart l + ls_lookahead l) ->
  update_hash g (ls_insh l) (ls_window l (str + 2)) = h3 g (ls_window l) str ->
  ls_insert l < Z.of_nat f ->
  let l' := fw_insert f g str l in
  exists Ins',
    ChainInv g (ls_window l') (ls_prev l') (ls_head l') (ls_strstart l') (ls_lookahead l') Ins'
    /\ (forall p, Ins' p -> p < ls_strstart l' - ls_insert l')
    /\ 0 <= ls_insert l' <= ls_insert l
    /\ (ls_insert l' <> 0 -> ls_lookahead l' + ls_insert l' < MIN_MATCH)
    /\ (ls_insert l' = 0 ->
        update_hash g (ls_insh l') (ls_window l' (ls_strstart l' + 2)) = h3 g (ls_window l') (ls_strstart l'))
    /\ ls_window l' = ls_window l /\ ls_strstart l' = ls_strstart l /\ ls_lookahead l' = ls_lookahead l.
Proof.
  induction f as [|f IH]; intros g wbits hbits l Ins str Hg IV Hlt Estr Hi0 Hs0 Hroom Hfill Hsync Hfuel l'.
  - cbn [Z.of_nat] in Hfuel. lia.
  - subst l'. cbn [fw_insert].
    destruct (Z.eqb_spec (ls_insert l) 0) as [E0|E0].
    + (* nothing pending *)
      exists Ins. split; [exact IV|]. split; [intros p Hp; pose proof (Hlt p Hp); lia|].
      split; [lia|]. split; [intros X; exfalso; exact (X E0)|].
      split; [intros _; rewrite Estr, E0, Z.sub_0_r in Hsync; exact Hsync|].
      repeat split; reflexivity.
    + cbv zeta. unfold MIN_MATCH.
      replace (str + 3 - 1) with (str + 2) by lia.
      set (h := update_hash g (ls_insh l) (ls_window l (str + 2))).
      pose proof (insert_any g wbits hbits (ls_window l) (ls_prev l) (ls_head l) (ls_strstart l) (ls_lookahead l)
                    Ins str (ls_insh l) Hg IV Hlt ltac:(lia) (Hfill E0) ltac:(lia) Hsync) as IV1.
      cbv zeta in IV1. fold h in IV1.
      match goal with |- context [if Z.ltb (ls_lookahead ?L + ls_insert ?L) 3 then _ else _] =>
        set (l4 := L) end.
      assert (E4 : ls_window l4 = ls_window l /\ ls_strstart l4 = ls_strstart l
                   /\ ls_lookahead l4 = ls_lookahead l /\ ls_insert l4 = ls_insert l - 1 /\ ls_insh l4 = h
                   /\ ls_prev l4 = zset (ls_prev l) (idx g str) (ls_head l h)
                   /\ ls_head l4 = zset (ls_head l) h (u16 str))
        by (unfold l4; lsimp; repeat split; reflexivity).
      destruct E4 as (W4 & S4 & A4 & I4 & H4 & P4 & D4).
      assert (IV4 : ChainInv g (ls_window l4) (ls_prev l4) (ls_head l4) (ls_strstart l4) (ls_lookahead l4)
                      (fun p => Ins p \/ p = str))
        by (rewrite W4, S4, A4, P4, D4; exact IV1).
      assert (Hsync4 : update_hash g (ls_insh l4) (ls_window l4 (str + 1 + 2)) = h3 g (ls_window l4) (str + 1)).
      { rewrite H4, W4. unfold h. rewrite Hsync. replace (str + 1 + 2) with (str + 3) by lia.
        exact (h3_roll g wbits hbits (ls_window l) str Hg). }
      destruct (Z.ltb_spec (ls_lookahead l4 + ls_insert l4) 3) as [Lt|Ge].
      * (* the loop stops: what is left is too short *)
        exists (fun p => Ins p \/ p = str).
        split; [exact IV4|].
        split; [intros p [Hp|Hp]; [pose proof (Hlt p Hp) | subst p]; rewrite S4, I4; lia|].
        split; [rewrite I4; lia|].
        split; [intros _; unfold MIN_MATCH; exact Lt|].
        split.
        { intros Z0. rewrite S4. replace (ls_strstart l) with (str + 1) by lia. rewrite I4 in Z0.
          exact Hsync4. }
        repeat split; assumption.
      * destruct (IH g wbits hbits l4 (fun p => Ins p \/ p = str) (str + 1) Hg IV4
                    ltac:(intros p [Hp|Hp]; [pose proof (Hlt p Hp) | subst p]; lia)
                    ltac:(rewrite S4, I4; lia) ltac:(rewrite I4; lia) ltac:(lia)
                    ltac:(rewrite S4, A4; exact Hroom)
                    ltac:(intros _; rewrite S4, A4; rewrite A4, I4 in Ge; lia)
                    Hsync4 ltac:(rewrite I4; cbn [Z.of_nat] in Hfuel; lia))
          as (Ins' & J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8).
        cbv zeta in *.
        exists Ins'. split; [exact J1|]. split; [exact J2|]. split; [rewrite I4 in J3; lia|].
        split; [exact J4|]. split; [exact J5|].
        split; [rewrite J6; exact W4|]. split; [rewrite J7; exact S4 | rewrite J8; exact A4].
Qed.

(* ========================================================================== *)
(** ** 3. The fill, step by step                                               *)
(* ========================================================================== *)

(** The read + blit + seed of one [fw_step]: the seed drains what the new bytes allow. *)
Lemma pendcl_blit_seed : forall g wbits hbits Ins l dat,
  GeomOk2 g wbits hbits ->
  PendCl g Ins l ->
  0 <= zlen dat ->
  ls_strstart l + ls_lookahead l + zlen dat <= 65536 ->
  exists Ins', PendCl g Ins' (fw_seed g (fwp_blit dat l)).
Proof.
  intros g wbits hbits Ins l dat Hg (Hc & Hi & Hlt) Hd Hroom.
  pose proof (chaincl_blit_seed g wbits hbits Ins (setL_insert 0 l) dat Hg Hc Hd) as Hcb.
  pose proof Hcb as [IVb _ _ _].
  set (lb := fwp_blit dat l).
  assert (Eb : ls_window lb = win_blit dat (ls_strstart l + ls_lookahead l) (ls_window l)
               /\ ls_strstart lb = ls_strstart l /\ ls_lookahead lb = ls_lookahead l + zlen dat
               /\ ls_insert lb = ls_insert l /\ ls_prev lb = ls_prev l /\ ls_head lb = ls_head l)
    by (unfold lb, fwp_blit; cbv zeta; lsimp; repeat split; reflexivity).
  destruct Eb as (Wb & Sb & Ab & Ib & Pb & Hb).
  assert (IV : ChainInv g (ls_window lb) (ls_prev lb) (ls_head lb) (ls_strstart lb) (ls_lookahead lb) Ins).
  { rewrite Wb, Sb, Ab, Pb, Hb.
    rewrite (fw_seed_insert0 g (fwp_blit dat (setL_insert 0 l)) ltac:(unfold fwp_blit; cbv zeta; lsimp; reflexivity))
      in IVb.
    destruct (Z.leb MIN_MATCH (ls_lookahead (fwp_blit dat (setL_insert 0 l)))); unfold fwp_blit in IVb;
      cbv zeta in IVb; lsimp; exact IVb. }
  unfold fw_seed. cbv zeta. fold lb.
  destruct (Z.leb_spec MIN_MATCH (ls_lookahead lb + ls_insert lb)) as [Gs|Gs].
  - (* the seed runs: drain *)
    set (str := ls_strstart lb - ls_insert lb).
    set (h1 := update_hash g (ls_window lb str) (ls_window lb (str + 1))).
    set (ls := setL_insh h1 lb).
    destruct (fw_insert_pend (Z.to_nat (ls_insert lb) + 1) g wbits hbits ls Ins str Hg
                ltac:(unfold ls; lsimp; exact IV)
                ltac:(intros p Hp; pose proof (Hlt p Hp); unfold str; rewrite Sb, Ib; lia)
                ltac:(unfold ls, str; lsimp; reflexivity)
                ltac:(unfold ls; lsimp; rewrite Ib; lia)
                ltac:(unfold str; rewrite Sb, Ib; lia)
                ltac:(unfold ls; lsimp; rewrite Sb, Ab; lia)
                ltac:(intros _; unfold ls, str; lsimp; unfold MIN_MATCH in Gs; lia)
                ltac:(unfold ls, h1; lsimp; unfold h3; reflexivity)
                ltac:(unfold ls; lsimp; rewrite Nat2Z.inj_add, Z2Nat.id by (rewrite Ib; lia); cbn [Z.of_nat]; lia))
      as (Ins' & J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8).
    cbv zeta in *.
    set (l' := fw_insert (Z.to_nat (ls_insert lb) + 1) g str ls) in *.
    exists Ins'.
    split; [|split; [unfold ls in J3; lsimp; rewrite J7; unfold ls; lsimp; rewrite Sb; rewrite Ib in J3; lia | exact J2]].
    constructor.
    + lsimp. exact J1.
    + intros p Hp. lsimp. pose proof (J2 p Hp). lia.
    + lsimp. reflexivity.
    + unfold SyncOK. lsimp. intros _ Hla3.
      destruct (Z.eq_dec (ls_insert l') 0) as [Z0|Z0]; [exact (J5 Z0)|].
      exfalso. pose proof (J4 Z0). unfold MIN_MATCH in *. lia.
  - (* no seed: nothing changes but the new bytes, and the sync is vacuous *)
    exists Ins. split; [|split; [rewrite Sb, Ib; exact Hi | intros p Hp; rewrite Sb, Ib; exact (Hlt p Hp)]].
    constructor.
    + lsimp. exact IV.
    + intros p Hp. lsimp. rewrite Sb. pose proof (Hlt p Hp). lia.
    + lsimp. reflexivity.
    + unfold SyncOK. lsimp. intros _ Hla3. exfalso. unfold MIN_MATCH in *. lia.
Qed.

(** The slide: SwChain's at the view, which the clamp on [insert] does not disturb. *)
Lemma pendcl_slide : forall g wbits hbits l st slid Ins,
  GeomOk2 g wbits hbits -> WinInv g slid l st -> PendCl g Ins l ->
  dg_w_size g + dg_max_dist g <= ls_strstart l ->
  PendCl g (fun p => 0 <= p /\ Ins (p + dg_w_size g)) (fwp_slide g l).
Proof.
  intros g wbits hbits l st slid Ins Hg Hw (Hc & Hi & Hlt) Hsl.
  pose proof (chaincl_slide g wbits hbits (setL_insert 0 l) st slid Ins Hg (wininv_ins g slid l st 0 Hw) Hc
                ltac:(lsimp; exact Hsl)) as Hc'.
  pose proof (go_maxd _ (g2_geom _ _ _ Hg)) as Hmd.
  pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)) as Hws.
  assert (E : setL_insert 0 (fwp_slide g l) = fwp_slide g (setL_insert 0 l)).
  { unfold fwp_slide, slide_hash. cbv zeta. lsimp.
    replace (Z.ltb (ls_strstart l - dg_w_size g) 0) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.ltb (ls_strstart l - dg_w_size g) (ls_insert l)); lsimp; reflexivity. }
  assert (Es : ls_strstart (fwp_slide g l) = ls_strstart l - dg_w_size g /\
               ls_insert (fwp_slide g l) = (if Z.ltb (ls_strstart l - dg_w_size g) (ls_insert l)
                                           then ls_strstart l - dg_w_size g else ls_insert l)).
  { unfold fwp_slide, slide_hash. cbv zeta. lsimp.
    destruct (Z.ltb (ls_strstart l - dg_w_size g) (ls_insert l)); lsimp; split; reflexivity. }
  destruct Es as [Es Ei].
  split; [rewrite E; exact Hc'|].
  rewrite Es, Ei.
  destruct (Z.ltb_spec (ls_strstart l - dg_w_size g) (ls_insert l)) as [C|C].
  - split; [lia|]. intros p [Hp0 Hp]. pose proof (Hlt _ Hp). lia.
  - split; [lia|]. intros p [Hp0 Hp]. pose proof (Hlt _ Hp). lia.
Qed.

Lemma pendcl_highwater : forall g wbits hbits Ins l,
  GeomOk2 g wbits hbits -> PendCl g Ins l -> PendCl g Ins (fw_highwater l).
Proof.
  intros g wbits hbits Ins l Hg (Hc & Hi & Hlt).
  pose proof (chaincl_highwater g wbits hbits Ins (setL_insert 0 l) Hg Hc) as Hc'.
  assert (E : setL_insert 0 (fw_highwater l) = fw_highwater (setL_insert 0 l)).
  { unfold fw_highwater. cbv zeta. lsimp.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; lsimp; reflexivity. }
  assert (Es : ls_strstart (fw_highwater l) = ls_strstart l /\ ls_insert (fw_highwater l) = ls_insert l).
  { unfold fw_highwater. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; lsimp; split; reflexivity. }
  destruct Es as [Es Ei].
  split; [rewrite E; exact Hc'|]. rewrite Es, Ei. split; [exact Hi | exact Hlt].
Qed.

Lemma fw_step_pend : forall g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st -> CkInv wrap st ->
  PendCl g Ins l ->
  exists Ins', PendCl g Ins' (snd (fst (fw_step g wrap l st))).
Proof.
  intros g wbits hbits wrap l st slid Ins Hg Hw Hck Hc.
  destruct (fw_step_pres g wrap l st slid (g2_geom _ _ _ Hg) Hw Hck) as (slid1 & HP & _).
  pose proof (sp_inv _ _ _ _ _ _ _ HP) as Hw1.
  pose proof (g2_u16 _ _ _ Hg) as Hu16.
  rewrite fw_step_shape in *.
  assert (Hpre : exists Ins', PendCl g Ins' (fst (fwp_pre g l))).
  { unfold fwp_pre. cbv zeta.
    destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l)) as [Hsl|Hsl]; cbn [fst].
    - exists (fun p => 0 <= p /\ Ins (p + dg_w_size g)).
      exact (pendcl_slide g wbits hbits l st slid Ins Hg Hw Hc Hsl).
    - exists Ins. exact Hc. }
  destruct Hpre as (Ins1 & Hc1).
  destruct (Z.eqb (zlen (zs_in st)) 0); cbn [fst snd] in Hw1 |- *.
  - exists Ins1. exact Hc1.
  - apply (pendcl_blit_seed g wbits hbits Ins1); [exact Hg | exact Hc1 | unfold zlen; lia|].
    pose proof (fw_seed_frame g (fwp_blit (fst (read_buf wrap (snd (fwp_pre g l)) st)) (fst (fwp_pre g l))))
      as (_ & Fs & Fa & _).
    pose proof (wi_room _ _ _ _ Hw1) as Rm. pose proof (wi_wsize _ _ _ _ Hw1) as Wz.
    rewrite Fs, Fa, Wz in Rm.
    unfold fwp_blit in Rm. cbv zeta in Rm. lsimp. lia.
Qed.

Lemma fw_loop_pend : forall f g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st -> CkInv wrap st ->
  PendCl g Ins l ->
  exists Ins', PendCl g Ins' (fst (fw_loop f g wrap l st)).
Proof.
  induction f as [|f IH]; intros g wbits hbits wrap l st slid Ins Hg Hw Hck Hc.
  - cbn [fw_loop fst]. exists Ins. exact Hc.
  - cbn [fw_loop].
    destruct (fw_step_pend g wbits hbits wrap l st slid Ins Hg Hw Hck Hc) as (Ins1 & Hc1).
    destruct (fw_step_pres g wrap l st slid (g2_geom _ _ _ Hg) Hw Hck) as (slid1 & HP1 & Hck1).
    destruct (fw_step g wrap l st) as [[brk l1] st1] eqn:Estep.
    cbn [fst snd] in Hc1, HP1, Hck1.
    destruct brk.
    + exists Ins1. exact Hc1.
    + destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0)).
      * exact (IH g wbits hbits wrap l1 st1 slid1 Ins1 Hg (sp_inv _ _ _ _ _ _ _ HP1) Hck1 Hc1).
      * exists Ins1. exact Hc1.
Qed.

Theorem fill_window_pend : forall g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st -> CkInv wrap st ->
  PendCl g Ins l ->
  exists Ins', PendCl g Ins' (fst (fill_window g wrap l st)).
Proof.
  intros g wbits hbits wrap l st slid Ins Hg Hw Hck Hc.
  unfold fill_window. cbv zeta. cbn [fst].
  destruct (fw_loop_pend (Z.to_nat (zlen (zs_in st)) + 2) g wbits hbits wrap l st slid Ins Hg Hw Hck Hc)
    as (Ins1 & Hc1).
  exists Ins1. exact (pendcl_highwater g wbits hbits Ins1 _ Hg Hc1).
Qed.

(* ========================================================================== *)
(** ** 4. DsInv at the view across the fill                                    *)
(* ========================================================================== *)

Theorem fill_pend : forall b g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks (ins_view s) -> pend_ok Ins s ->
  exists slid' Ins',
    DsInv g wrap slid' Ins' toks (ins_view (fill_if b s))
    /\ pend_ok Ins' (fill_if b s)
    /\ StepPres g slid slid' (d_ls s) (d_ls (fill_if b s)) (d_strm s) (d_strm (fill_if b s))
    /\ d_ts (fill_if b s) = d_ts s
    /\ d_status (fill_if b s) = d_status s
    /\ d_cfg (fill_if b s) = d_cfg s
    /\ d_wrap (fill_if b s) = d_wrap s.
Proof.
  intros b g wbits hbits wrap slid Ins toks s Hg HI Hp.
  pose proof (di_win _ _ _ _ _ _ HI) as HWv.
  pose proof (di_ck _ _ _ _ _ _ HI) as HK.
  pose proof (di_chain _ _ _ _ _ _ HI) as HC.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  unfold ins_view in HWv, HK, HC, Ecfg, Ewrap. cbn [d_ls d_strm d_cfg d_wrap setD_ls] in HWv, HK, HC, Ecfg, Ewrap.
  pose proof (wininv_unins g slid (d_ls s) (d_strm s) 0 HWv) as HW.
  assert (HPc : PendCl g Ins (d_ls s)) by (destruct Hp as [Hp1 Hp2]; split; [exact HC | split; assumption]).
  unfold fill_if.
  destruct b.
  - (* a real fill *)
    cbv zeta. rewrite Ecfg, Ewrap.
    destruct (fill_window_pres g wrap (d_ls s) (d_strm s) slid (g2_geom _ _ _ Hg) HW HK) as (slid1 & HP & HK1).
    destruct (fill_window_pend g wbits hbits wrap (d_ls s) (d_strm s) slid Ins Hg HW HK HPc)
      as (Ins1 & (HC1 & Hi1 & Hlt1)).
    exists slid1, Ins1.
    split.
    + unfold ins_view. constructor; cbn [d_cfg d_wrap d_ts d_ls d_strm setD_ls setD_strm];
        try (rewrite Ecfg + rewrite Ewrap; reflexivity); try reflexivity.
      * exact (wininv_ins g slid1 _ _ 0 (sp_inv _ _ _ _ _ _ _ HP)).
      * exact HK1.
      * exact HC1.
      * exact (di_buf _ _ _ _ _ _ HI).
      * exact (di_freq _ _ _ _ _ _ HI).
      * exact (di_enc _ _ _ _ _ _ HI).
      * pose proof (di_res _ _ _ _ _ _ HI) as R. unfold ins_view in R. cbn [d_ls d_strm setD_ls] in R. lsimp.
        apply (res_steppres g slid slid1 (d_ls s) _ (d_strm s) _ toks HW HP).
        -- pose proof (di_bb0 _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp. exact B.
        -- pose proof (di_bble _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp. exact B.
        -- pose proof (di_ma _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp.
           destruct B as [E|E]; lia.
        -- exact R.
      * pose proof (sp_bs _ _ _ _ _ _ _ HP).
        pose proof (di_bb0 _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp. lia.
      * pose proof (sp_bs _ _ _ _ _ _ _ HP). pose proof (sp_ss _ _ _ _ _ _ _ HP).
        pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
        pose proof (di_bble _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp.
        rewrite Ema. lia.
      * pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
        pose proof (di_ma _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp.
        rewrite Ema. exact B.
      * pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
        pose proof (sp_sslb _ _ _ _ _ _ _ HP) as Esslb.
        pose proof (di_ma1 _ _ _ _ _ _ HI) as Hma1. unfold ins_view in Hma1. cbn [d_ls setD_ls] in Hma1. lsimp.
        pose proof (go_maxd _ (g2_geom _ _ _ Hg)).
        pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)).
        rewrite Ema. intros E1.
        destruct Esslb as [E|E]; [rewrite E; exact (Hma1 E1) | lia].
      * pose proof (di_cand _ _ _ _ _ _ HI) as Cd. unfold ins_view in Cd. cbn [d_ls d_strm setD_ls] in Cd.
        unfold MatchCand in *. lsimp.
        apply (matchcand_steppres g slid slid1 (d_ls s) _ (d_strm s) _ HW HP). exact Cd.
      * pose proof (di_pl _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp.
        rewrite (sp_pl _ _ _ _ _ _ _ HP). exact B.
      * pose proof (di_ml _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ls setD_ls] in B. lsimp.
        rewrite (sp_ml _ _ _ _ _ _ _ HP). exact B.
      * pose proof (di_sn _ _ _ _ _ _ HI) as B. unfold ins_view in B. cbn [d_ts setD_ls] in B. exact B.
    + split; [split; [exact Hi1 | exact Hlt1]|].
      split; [exact HP|].
      cbn [d_ts d_status d_cfg d_wrap setD_ls setD_strm]. repeat split; first [reflexivity | exact Ecfg | exact Ewrap].
  - (* no fill *)
    exists slid, Ins. split; [exact HI|]. split; [exact Hp|].
    split; [apply steppres_refl; exact HW|].
    repeat split; reflexivity.
Qed.

