(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dStored —        D4d: deflate_stored keeps D4dRank's [RK] (or ends the data at Z_FINISH).

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Every stored block deflate_stored writes carries at least one byte, from the window (block_start moves) or from
    the input (the input shrinks), except the empty final block at Z_FINISH.  So a block lowers the work left.
    The premises are the geometry's (w_size >= 1, w_size <= window_size, pending_buf_size >= 8), the writer's bit
    count in 0..16, and strstart <= window_size; all hold at M2's level-0 open state. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank Core.ZL2.D4dTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Small facts *)

Lemma zmin_min' : forall a b, zmin a b = Z.min a b.
Proof. intros a b. unfold zmin. destruct (Z.ltb_spec b a); lia. Qed.

Lemma rb_exact : forall w n st, 0 <= n -> n <= zlen (zs_in st) -> zlen (fst (read_buf w n st)) = n.
Proof.
  intros w n st H0 H1. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (zlen (zs_in st))) as [L|L]; [destruct (Z.eqb_spec n 0) | destruct (Z.eqb_spec (zlen (zs_in st)) 0)];
    cbn [fst]; unfold zlen in *; cbn [length]; try lia; rewrite length_map, length_firstn; lia.
Qed.

Lemma tsb_parts : forall d n last ts, ts_symnext (tr_stored_block d n last ts) = ts_symnext ts
  /\ bw_valid (ts_bw (tr_stored_block d n last ts)) = 0.
Proof.
  intros d n last ts. unfold tr_stored_block. cbv zeta. cbn [ts_bw set_bw ts_symnext bw_valid].
  split; [reflexivity|]. unfold bw_put_short, bw_put_byte, bw_windup. cbv zeta. cbn [bw_valid].
  reflexivity.
Qed.

Lemma fp_valid : forall s, bw_valid (ts_bw (d_ts (flush_pending s))) = bw_valid (bw_flush (ts_bw (d_ts s))).
Proof. intros s. unfold flush_pending, tr_flush_bits. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

(** ** 2. One trip of the copy loop *)

Definition SV (s : DSt) : Prop := 0 <= bw_valid (ts_bw (d_ts s)) <= 16.

Lemma dst_step_spec : forall f mb s brk last s', 1 <= mb -> rkI s -> SV s ->
  dst_step f mb s = (brk, last, s') ->
  (brk = true /\ last = 0 /\ s' = s)
  \/ (brk = false /\ (last = 0 \/ (last = 1 /\ f = Z_FINISH)) /\ rkI s' /\ bw_valid (ts_bw (d_ts s')) = 0
      /\ ls_strstart (d_ls s') = ls_strstart (d_ls s) /\ ls_windowsize (d_ls s') = ls_windowsize (d_ls s)
      /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ zlen (zs_in (d_strm s')) <= zlen (zs_in (d_strm s))
      /\ (last = 0 -> rkC s' < rkC s) /\ rkC s' <= rkC s).
Proof.
  intros f mb s brk last s' Hmb Is Vs E.
  pose proof Is as (I1 & I2 & I3). unfold SV in Vs.
  unfold dst_step in E. cbv zeta in E.
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3)) as [Hlt|Hge].
  { injection E as <- <- <-. left. split; [reflexivity | split; reflexivity]. }
  cbv iota in E. rewrite !zmin_min' in E.
  set (left0 := ls_strstart (d_ls s) - ls_blockstart (d_ls s)) in E.
  set (avail := zlen (zs_in (d_strm s))) in E.
  set (h0 := Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3) in *.
  assert (Hh0 : 5 <= h0 <= 7)
    by (unfold h0; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm s) - h0))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail; apply zlen_nn).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= left0 + avail) by (unfold len0, MAX_STORED; lia).
  match type of E with context [if ?c then (true, 0, s) else _] => destruct c eqn:Ebr end.
  { injection E as <- <- <-. left. split; [reflexivity | split; reflexivity]. }
  (* not a break: a block of at least one byte, or the empty final block at Z_FINISH *)
  assert (Hnb : 1 <= len0 \/ (f = Z_FINISH /\ len0 = left0 + avail)).
  { destruct (Z.eqb_spec len0 0) as [E0|E0]; [|left; lia].
    right. rewrite E0 in Ebr. apply andb_false_iff in Ebr. destruct Ebr as [Ebr|Ebr]; [apply Z.ltb_ge in Ebr; lia|].
    apply orb_false_iff in Ebr. destruct Ebr as [Ebr1 Ebr3]. apply orb_false_iff in Ebr1. destruct Ebr1 as [Ebr1 _].
    change (0 =? 0) with true in Ebr1. cbn [andb] in Ebr1. apply negb_false_iff, Z.eqb_eq in Ebr1.
    apply negb_false_iff, Z.eqb_eq in Ebr3. split; [exact Ebr1 | lia]. }
  set (last0 := if (f =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  assert (Hlast : last0 = 0 \/ (last0 = 1 /\ f = Z_FINISH)).
  { unfold last0. destruct (Z.eqb_spec f Z_FINISH) as [Ef|N].
    - cbn [andb].
      destruct (len0 =? left0 + avail); [right; split; [reflexivity | exact Ef] | left; reflexivity].
    - cbn [andb]. left; reflexivity. }
  assert (Hl1 : last0 = 0 -> 1 <= len0).
  { intros L0. destruct Hnb as [H|(Hf & Hq)]; [exact H|]. exfalso. unfold last0 in L0.
    rewrite (proj2 (Z.eqb_eq f Z_FINISH) Hf), (proj2 (Z.eqb_eq len0 (left0 + avail)) Hq) in L0.
    cbn [andb] in L0. discriminate L0. }
  (* the header *)
  match goal with E : context [flush_pending (setD_ts ?T s)] |- _ => set (u1 := setD_ts T s) in E end.
  assert (U1 : d_ls u1 = d_ls s /\ d_strm u1 = d_strm s /\ ts_symnext (d_ts u1) = ts_symnext (d_ts s)
               /\ bw_valid (ts_bw (d_ts u1)) = 0 /\ d_cfg u1 = d_cfg s /\ d_wrap u1 = d_wrap s).
  { unfold u1. cbn [d_ls d_strm d_ts d_cfg d_wrap setD_ts ts_bw set_bw bw_valid ts_symnext].
    destruct (tsb_parts [] 0 last0 (d_ts s)) as (S0 & V0).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact S0|]. split; [exact V0|]. split; reflexivity. }
  destruct U1 as (UL & US & USy & UV & UC & UW).
  destruct (fp_parts u1) as (FL & FI & FS & _ & FV).
  destruct (flush_pending_frame u1) as (_ & FC & FW & _).
  assert (FV0 : bw_valid (ts_bw (d_ts (flush_pending u1))) = 0).
  { assert (Bf : bw_valid (bw_flush (ts_bw (d_ts u1))) = 0).
    { unfold bw_flush. destruct (Z.eqb_spec (bw_valid (ts_bw (d_ts u1))) 16); [lia|].
      destruct (Z.leb_spec 8 (bw_valid (ts_bw (d_ts u1)))); [lia | exact UV]. }
    rewrite fp_valid. exact Bf. }
  set (s1 := flush_pending u1) in E, FL, FI, FS, FV, FC, FW, FV0.
  set (left := Z.min left0 len0) in E.
  injection E as <- <- <-.
  right. split; [reflexivity|]. split; [exact Hlast|].
  assert (Hdat : forall w n st, zlen (zs_in (snd (read_buf w n st))) <= zlen (zs_in st))
    by (intros w n st; destruct (rb_len w n st) as (R & _); pose proof (zlen_nn (fst (read_buf w n st))); lia).
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - (* the block is all input *)
    destruct (Z.eqb_spec len0 0) as [EN|EN]; cbv iota.
    + unfold rkI, rkC. rewrite FL, FI, FS, USy, UL, US. rewrite UC in FC. rewrite UW in FW.
      repeat split; first [lia | assumption | (intros L0; pose proof (Hl1 L0); lia)].
    + cbn [d_ls d_strm d_ts d_cfg d_wrap setD_strm].
      assert (Hrd : zlen (fst (read_buf (d_wrap s1) len0 (d_strm s1))) = len0).
      { apply rb_exact; [lia|]. rewrite FI, US. unfold avail in Hlen0. lia. }
      destruct (rb_len (d_wrap s1) len0 (d_strm s1)) as (R1 & _).
      unfold rkI, rkC. cbn [d_ls d_strm d_ts setD_strm zs_in setZ_out setZ_availout setZ_totalout].
      rewrite FL, FS, USy, UL. rewrite FI, US in R1.
      rewrite UC in FC. rewrite UW in FW.
      pose proof (zlen_nn (fst (read_buf (d_wrap s1) len0 (d_strm s1)))) as Z1.
      repeat split; first [lia | assumption].
  - (* the window's pending bytes first, then input *)
    assert (Hleft : 1 <= left <= left0) by (unfold left; destruct Hnb as [H|(Hf & Hq)]; lia).
    cbn [d_ls d_strm d_ts d_cfg d_wrap setD_strm setD_ls].
    destruct (Z.eqb_spec (len0 - left) 0) as [EN|EN]; cbv iota;
      cbn [d_ls d_strm d_ts d_cfg d_wrap setD_strm setD_ls].
    + unfold rkI, rkC. cbn [d_ls d_strm d_ts setD_strm setD_ls ls_strstart ls_blockstart ls_lookahead ls_matchavail
                            ls_windowsize setL_blockstart zs_in setZ_out setZ_availout setZ_totalout].
      rewrite FL, FI, FS, USy, UL, US. rewrite UC in FC. rewrite UW in FW.
      unfold left0 in *. repeat split; first [lia | assumption].
    + destruct (rb_len (d_wrap s1) (len0 - left)
                  (setZ_out (zs_out (d_strm s1) ++ win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left)
                    (setZ_availout (zs_availout (d_strm s1) - left)
                      (setZ_totalout (zs_totalout (d_strm s1) + left) (d_strm s1))))) as (R1 & _).
      pose proof (zlen_nn (fst (read_buf (d_wrap s1) (len0 - left)
                  (setZ_out (zs_out (d_strm s1) ++ win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left)
                    (setZ_availout (zs_availout (d_strm s1) - left)
                      (setZ_totalout (zs_totalout (d_strm s1) + left) (d_strm s1))))))) as R2.
      cbn [zs_in setZ_out setZ_availout setZ_totalout] in R1.
      unfold rkI, rkC. cbn [d_ls d_strm d_ts setD_strm setD_ls ls_strstart ls_blockstart ls_lookahead ls_matchavail
                            ls_windowsize setL_blockstart zs_in setZ_out setZ_availout setZ_totalout].
      rewrite FL, FS, USy, UL. rewrite FL, UL in R1, R2. rewrite FI, US in R1. rewrite UC in FC. rewrite UW in FW.
      unfold left0 in *. repeat split; first [lia | assumption].
Qed.

(** ** 3. The copy loop *)

Lemma dst_loop_spec : forall fuel f mb s last s', 1 <= mb -> rkI s -> SV s ->
  dst_loop fuel f mb s = (last, s') ->
  rkI s' /\ SV s' /\ ls_strstart (d_ls s') = ls_strstart (d_ls s)
  /\ ls_windowsize (d_ls s') = ls_windowsize (d_ls s) /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s
  /\ zlen (zs_in (d_strm s')) <= zlen (zs_in (d_strm s))
  /\ ((last = 0 /\ RK s s') \/ (last = 1 /\ f = Z_FINISH /\ RK0 s s')).
Proof.
  induction fuel as [|n IH]; intros f mb s last s' Hmb Is Vs E; cbn [dst_loop] in E.
  - injection E as <- <-. split; [exact Is|]. split; [exact Vs|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. left. split; [reflexivity | apply rk_refl].
  - destruct (dst_step f mb s) as [[brk l1] s1] eqn:Es.
    destruct (dst_step_spec f mb s brk l1 s1 Hmb Is Vs Es)
      as [(-> & -> & ->) | (-> & Hl & I1 & V1 & S1 & W1 & C1 & R1 & N1 & L1 & C1')].
    + injection E as <- <-. split; [exact Is|]. split; [exact Vs|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. left. split; [reflexivity | apply rk_refl].
    + assert (V1' : SV s1) by (unfold SV; lia).
      destruct Hl as [-> | (-> & Hf)].
      * change (Z.eqb 0 0) with true in E. cbv iota in E.
        destruct (IH f mb s1 last s' Hmb I1 V1' E) as (I2 & V2 & S2 & W2 & C2 & R2 & N2 & H2).
        assert (RK1 : RK s s1) by (apply rk_less; intros _; split; [exact I1 | exact (L1 eq_refl)]).
        split; [exact I2|]. split; [exact V2|]. split; [lia|]. split; [lia|]. split; [congruence|].
        split; [congruence|]. split; [lia|].
        destruct H2 as [(L & R) | (L & F & R)]; [left; split; [exact L | exact (rk_trans _ _ _ RK1 R)]|].
        right. split; [exact L|]. split; [exact F|]. exact (rk0_trans _ _ _ (rk0_of _ _ RK1) R).
      * change (Z.eqb 1 0) with false in E. cbv iota in E. injection E as <- <-.
        split; [exact I1|]. split; [exact V1'|]. split; [exact S1|]. split; [exact W1|]. split; [exact C1|].
        split; [exact R1|]. split; [exact N1|]. right. split; [reflexivity|]. split; [exact Hf|].
        intros _. split; [exact I1 | exact C1'].
Qed.

(** ** 4. The window bookkeeping after the loop *)

Lemma highwater_parts : forall x, RK x (dst_highwater x)
  /\ ls_strstart (d_ls (dst_highwater x)) = ls_strstart (d_ls x)
  /\ ls_windowsize (d_ls (dst_highwater x)) = ls_windowsize (d_ls x)
  /\ d_cfg (dst_highwater x) = d_cfg x /\ d_wrap (dst_highwater x) = d_wrap x
  /\ zs_in (d_strm (dst_highwater x)) = zs_in (d_strm x) /\ d_ts (dst_highwater x) = d_ts x.
Proof.
  intros x. unfold dst_highwater. destruct (Z.ltb _ _).
  - split; [apply rk_same; unfold rkI, rkC, rkT, rkV; kvs;
            [intros X; exact X | reflexivity | reflexivity | intros X; exact X]|].
    kvs. repeat split; reflexivity.
  - split; [apply rk_refl|]. repeat split; reflexivity.
Qed.

Lemma win_update_spec : forall g used s1, 1 <= dg_w_size g -> dg_w_size g <= ls_windowsize (d_ls s1) ->
  0 <= used -> ls_strstart (d_ls s1) <= ls_windowsize (d_ls s1) ->
  RK s1 (dst_highwater (dst_win_update g used s1))
  /\ ls_strstart (d_ls (dst_highwater (dst_win_update g used s1)))
     <= ls_windowsize (d_ls (dst_highwater (dst_win_update g used s1)))
  /\ ls_windowsize (d_ls (dst_highwater (dst_win_update g used s1))) = ls_windowsize (d_ls s1)
  /\ d_cfg (dst_highwater (dst_win_update g used s1)) = d_cfg s1
  /\ d_wrap (dst_highwater (dst_win_update g used s1)) = d_wrap s1
  /\ zs_in (d_strm (dst_highwater (dst_win_update g used s1))) = zs_in (d_strm s1)
  /\ (SV s1 -> SV (dst_highwater (dst_win_update g used s1))).
Proof.
  intros g used s1 Hws Hwsz Hu Hss.
  assert (HW : forall x, d_ls (dst_highwater x) = setL_highwater (ls_highwater (d_ls (dst_highwater x)))
                 (d_ls x) /\ d_ts (dst_highwater x) = d_ts x /\ d_strm (dst_highwater x) = d_strm x
                 /\ d_cfg (dst_highwater x) = d_cfg x /\ d_wrap (dst_highwater x) = d_wrap x).
  { intros x. unfold dst_highwater. destruct (Z.ltb _ _); cbn [d_ls d_ts d_strm d_cfg d_wrap setD_ls];
      [| destruct (d_ls x)]; repeat split; reflexivity. }
  destruct (HW (dst_win_update g used s1)) as (H1 & H2 & H3 & H4 & H5).
  set (w := dst_win_update g used s1) in *.
  assert (Hw : RK s1 w /\ ls_strstart (d_ls w) <= ls_windowsize (d_ls w)
               /\ ls_windowsize (d_ls w) = ls_windowsize (d_ls s1) /\ d_cfg w = d_cfg s1 /\ d_wrap w = d_wrap s1
               /\ zs_in (d_strm w) = zs_in (d_strm s1) /\ (SV s1 -> SV w)).
  { unfold w, dst_win_update. destruct (Z.eqb_spec used 0) as [U0|U0].
    { cbv iota. split; [apply rk_refl|]. split; [exact Hss|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity | intros V; exact V]. }
    cbv zeta.
    assert (TS : forall t, ts_symnext (set_matches t (d_ts s1)) = ts_symnext (d_ts s1)
                           /\ ts_bw (set_matches t (d_ts s1)) = ts_bw (d_ts s1)) by (intros t; split; reflexivity).
    match goal with |- context [setD_ts ?T (setD_ls (setL_blockstart (ls_strstart ?L) ?L) s1)] =>
      assert (TT : ts_symnext T = ts_symnext (d_ts s1) /\ ts_bw T = ts_bw (d_ts s1))
        by (repeat match goal with |- context [if ?c then _ else _] => destruct c end;
            first [apply TS | split; reflexivity]);
      assert (LL : ls_lookahead L = ls_lookahead (d_ls s1) /\ ls_matchavail L = ls_matchavail (d_ls s1)
                   /\ ls_windowsize L = ls_windowsize (d_ls s1) /\ ls_strstart L <= ls_windowsize (d_ls s1))
        by (repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; kvs;
            repeat match goal with H : (_ <=? _) = _ |- _ => first [apply Z.leb_le in H | apply Z.leb_gt in H]
                               | H : (_ <? _) = _ |- _ => first [apply Z.ltb_lt in H | apply Z.ltb_ge in H] end;
            unfold zmin; repeat split; lia);
      set (TT0 := T) in *; set (LL0 := L) in * end.
    destruct TT as (T1 & T2). destruct LL as (L1 & L2 & L3 & L4).
    split.
    - intros (I1 & I2 & I3). unfold rkI, rkC, rkT, rkV. kvs. rewrite T1, T2, L1, L2.
      split; [repeat split; lia|]. split; [lia|]. right. split; [reflexivity | intros V; exact V].
    - kvs. split; [lia|]. split; [exact L3|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. unfold SV. kvs. rewrite T2. intros V; exact V. }
  clearbody w.
  destruct Hw as (R & S & W & C & Wr & I & V).
  destruct (highwater_parts w) as (RH & SH & WH & CH & WrH & IH & TH).
  split; [exact (rk_trans _ _ _ R RH)|].
  rewrite SH, WH, CH, WrH, IH.
  split; [exact S|]. split; [exact W|]. split; [exact C|]. split; [exact Wr|]. split; [exact I|].
  unfold SV. rewrite TH. exact V.
Qed.

(** ** 5. The tail, in three named pieces *)

Definition tr_p (g : DeflGeom) (s3 : DSt) : LSt * Z * bool :=
  let ws := dg_w_size g in
  let l3 := d_ls s3 in
  let havea := ls_windowsize l3 - ls_strstart l3 in
  if (Z.ltb havea (zlen (zs_in (d_strm s3)))) && (Z.leb ws (ls_blockstart l3))
  then let ss := ls_strstart l3 - ws in
       let l4 := setL_strstart ss
                   (setL_blockstart (ls_blockstart l3 - ws)
                     (setL_window (win_move 0 ws ss (ls_window l3)) l3)) in
       let l5 := if Z.ltb ss (ls_insert l4) then setL_insert ss l4 else l4 in
       (l5, havea + ws, true)
  else (l3, havea, false).

Definition tr_s4 (g : DeflGeom) (s3 : DSt) : DSt :=
  let p := tr_p g s3 in
  let ts6 := if snd p && Z.ltb (ts_matches (d_ts s3)) 2
             then set_matches (ts_matches (d_ts s3) + 1) (d_ts s3) else d_ts s3 in
  setD_ts ts6 (setD_ls (fst (fst p)) s3).

Definition tr_have (s4 : DSt) (haveb : Z) : Z := zmin haveb (zlen (zs_in (d_strm s4))).

Definition tr_s5 (g : DeflGeom) (s4 : DSt) (have : Z) : DSt :=
  if Z.eqb have 0 then s4
  else
    let r2 := read_buf (d_wrap s4) have (d_strm s4) in
    let dat := fst r2 in
    let l7 := setL_window (win_blit dat (ls_strstart (d_ls s4)) (ls_window (d_ls s4))) (d_ls s4) in
    let l8 := setL_insert (ls_insert l7 + zmin have (dg_w_size g - ls_insert l7))
                (setL_strstart (ls_strstart l7 + have) l7) in
    setD_ls l8 (setD_strm (snd r2) s4).

Definition tr_emit (flush : Z) (g : DeflGeom) (s6 : DSt) : BlockState * DSt :=
  let have2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3 in
  let have2 := zmin (dg_pending_buf_size g - have2a) MAX_STORED in
  let mb2 := zmin have2 (dg_w_size g) in
  let left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6) in
  if (Z.leb mb2 left)
     || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH)
         && negb (Z.eqb flush Z_NO_FLUSH)
         && (Z.eqb (zlen (zs_in (d_strm s6))) 0)
         && (Z.leb left have2))
  then
    let len := zmin left have2 in
    let last := if (Z.eqb flush Z_FINISH) && (Z.eqb (zlen (zs_in (d_strm s6))) 0)
                   && (Z.eqb len left) then 1 else 0 in
    let dat := win_take (ls_window (d_ls s6)) (ls_blockstart (d_ls s6)) len in
    let s7 := setD_ts (tr_stored_block dat len last (d_ts s6))
                (setD_ls (setL_blockstart (ls_blockstart (d_ls s6) + len) (d_ls s6)) s6) in
    let s8 := flush_pending s7 in
    (if Z.eqb last 0 then NeedMore else FinishStarted, s8)
  else (NeedMore, s6).

Lemma dst_tail_split : forall f g s3, dst_tail f g s3 =
  (if negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb f Z_FINISH)
          && (Z.eqb (zlen (zs_in (d_strm s3))) 0)
          && (Z.eqb (ls_strstart (d_ls s3)) (ls_blockstart (d_ls s3)))
   then (BlockDone, s3)
   else tr_emit f g (dst_highwater (tr_s5 g (tr_s4 g s3) (tr_have (tr_s4 g s3) (snd (fst (tr_p g s3))))))).
Proof.
  intros f g s3. cbv beta delta [dst_tail].
  refine (LetStep.if_map (fun r => r) _ _ _ _ _ _ eq_refl eq_refl _).
  (* both sides hold the same slide, the same refill and the same high-water mark: a variable stands for each *)
  do 3 LetStep.drop_let.
  lazymatch goal with |- (let p := ?P in @?b p) = _ =>
    change (tr_p g s3) with P; cbv beta delta [tr_s4]; change (tr_p g s3) with P; generalize P end.
  intros p. cbv beta iota delta [fst snd]. do 7 LetStep.drop_let.
  lazymatch goal with |- _ = ?F (dst_highwater ?f) => LetStep.meet_let f end.
  lazymatch goal with |- _ = ?F ?f => LetStep.meet_let f end.
  reflexivity.
Qed.

Lemma tr_s4_spec : forall g s3, 1 <= dg_w_size g -> ls_strstart (d_ls s3) <= ls_windowsize (d_ls s3) ->
  RK s3 (tr_s4 g s3) /\ rkC (tr_s4 g s3) = rkC s3
  /\ snd (fst (tr_p g s3)) = ls_windowsize (d_ls (tr_s4 g s3)) - ls_strstart (d_ls (tr_s4 g s3))
  /\ 0 <= snd (fst (tr_p g s3))
  /\ zs_in (d_strm (tr_s4 g s3)) = zs_in (d_strm s3) /\ d_cfg (tr_s4 g s3) = d_cfg s3
  /\ d_wrap (tr_s4 g s3) = d_wrap s3 /\ ts_bw (d_ts (tr_s4 g s3)) = ts_bw (d_ts s3)
  /\ ts_symnext (d_ts (tr_s4 g s3)) = ts_symnext (d_ts s3).
Proof.
  intros g s3 Hws Hss. unfold tr_s4, tr_p. cbv zeta.
  destruct ((Z.ltb (ls_windowsize (d_ls s3) - ls_strstart (d_ls s3)) (zlen (zs_in (d_strm s3))))
            && (Z.leb (dg_w_size g) (ls_blockstart (d_ls s3)))) eqn:Esl; cbn [fst snd andb].
  - assert (LL : forall l, l = (if Z.ltb (ls_strstart (d_ls s3) - dg_w_size g)
                                   (ls_insert (setL_strstart (ls_strstart (d_ls s3) - dg_w_size g)
                                     (setL_blockstart (ls_blockstart (d_ls s3) - dg_w_size g)
                                       (setL_window (win_move 0 (dg_w_size g) (ls_strstart (d_ls s3) - dg_w_size g)
                                         (ls_window (d_ls s3))) (d_ls s3)))))
                                 then setL_insert (ls_strstart (d_ls s3) - dg_w_size g)
                                        (setL_strstart (ls_strstart (d_ls s3) - dg_w_size g)
                                          (setL_blockstart (ls_blockstart (d_ls s3) - dg_w_size g)
                                            (setL_window (win_move 0 (dg_w_size g) (ls_strstart (d_ls s3) - dg_w_size g)
                                              (ls_window (d_ls s3))) (d_ls s3))))
                                 else setL_strstart (ls_strstart (d_ls s3) - dg_w_size g)
                                        (setL_blockstart (ls_blockstart (d_ls s3) - dg_w_size g)
                                          (setL_window (win_move 0 (dg_w_size g) (ls_strstart (d_ls s3) - dg_w_size g)
                                            (ls_window (d_ls s3))) (d_ls s3)))) ->
                 ls_strstart l = ls_strstart (d_ls s3) - dg_w_size g
                 /\ ls_blockstart l = ls_blockstart (d_ls s3) - dg_w_size g
                 /\ ls_lookahead l = ls_lookahead (d_ls s3) /\ ls_matchavail l = ls_matchavail (d_ls s3)
                 /\ ls_windowsize l = ls_windowsize (d_ls s3))
      by (intros l ->; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
          kvs; repeat split; reflexivity).
    clear LL.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end.
    all: split; [apply rk_same; unfold rkI, rkC, rkT, rkV; kvs; cbn [ts_bw ts_symnext set_matches];
                 [intros (I1 & I2 & I3); repeat split; lia | lia | reflexivity | intros V; exact V]|].
    all: unfold rkC; kvs; cbn [ts_bw ts_symnext set_matches].
    all: split; [lia|]; split; [lia|]; split; [lia|].
    all: split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; reflexivity.
  - split; [apply rk_same; unfold rkI, rkC, rkT, rkV; kvs; [intros X; exact X | reflexivity | reflexivity | intros X; exact X]|].
    kvs. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma tr_s5_spec : forall g s4 have, 0 <= have <= zlen (zs_in (d_strm s4)) ->
  (rkI s4 -> rkI (tr_s5 g s4 have)) /\ rkC (tr_s5 g s4 have) = rkC s4 - 5 * have
  /\ rkT (tr_s5 g s4 have) = rkT s4 /\ d_ts (tr_s5 g s4 have) = d_ts s4
  /\ d_cfg (tr_s5 g s4 have) = d_cfg s4 /\ d_wrap (tr_s5 g s4 have) = d_wrap s4.
Proof.
  intros g s4 have Hh. unfold tr_s5. destruct (Z.eqb_spec have 0) as [H0|H0].
  - split; [intros X; exact X|]. split; [lia|]. repeat split; reflexivity.
  - cbv zeta. destruct (rb_len (d_wrap s4) have (d_strm s4)) as (R1 & O1).
    pose proof (rb_exact (d_wrap s4) have (d_strm s4) ltac:(lia) ltac:(lia)) as R2.
    split; [unfold rkI; kvs; intros (I1 & I2 & I3); repeat split; lia|].
    split; [unfold rkC; kvs; lia|].
    split; [unfold rkT; kvs; rewrite O1; reflexivity|]. repeat split; reflexivity.
Qed.

Lemma tr_emit_spec : forall f g s6 bs t', rkI s6 -> SV s6 -> 8 <= dg_pending_buf_size g -> 1 <= dg_w_size g ->
  tr_emit f g s6 = (bs, t') ->
  (bs = NeedMore /\ RK s6 t') \/ (bs = FinishStarted /\ f = Z_FINISH /\ RK0 s6 t').
Proof.
  intros f g s6 bs t' Is Vs Hp Hw E. pose proof Is as (I1 & I2 & I3). unfold SV in Vs.
  unfold tr_emit in E. cbv zeta in E.
  set (h2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3) in E.
  assert (Hh2a : 5 <= h2a <= 7)
    by (unfold h2a; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  rewrite !zmin_min' in E.
  set (h2 := Z.min (dg_pending_buf_size g - h2a) MAX_STORED) in E.
  assert (Hh2 : 1 <= h2) by (unfold h2, MAX_STORED; lia).
  set (lf := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ injection E as <- <-. left. split; [reflexivity | apply rk_refl]. }
  set (len := Z.min lf h2) in E.
  assert (Hlen : 0 <= len <= lf) by (unfold len, lf; lia).
  set (last := if (f =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? lf) then 1 else 0) in E.
  (* a block of at least one byte, or the empty final block *)
  assert (Hl : 1 <= len \/ (last = 1 /\ f = Z_FINISH)).
  { apply orb_true_iff in Ec. destruct Ec as [Ec|Ec].
    - left. apply Z.leb_le in Ec. unfold len. lia.
    - apply andb_prop in Ec. destruct Ec as (Ec & Ec4). apply andb_prop in Ec. destruct Ec as (Ec & Ec3).
      apply andb_prop in Ec. destruct Ec as (Ec1 & _). apply Z.leb_le in Ec4.
      apply orb_true_iff in Ec1. destruct Ec1 as [Ec1|Ec1].
      + left. apply negb_true_iff, Z.eqb_neq in Ec1. unfold len. lia.
      + destruct (Z.eqb_spec lf 0) as [L0|L0]; [|left; unfold len; lia].
        right. apply Z.eqb_eq in Ec1. unfold last. rewrite Ec1, Ec3.
        replace (len =? lf) with true by (symmetry; apply Z.eqb_eq; unfold len; lia). split; reflexivity. }
  assert (Hlast : last = 0 \/ (last = 1 /\ f = Z_FINISH)).
  { unfold last. destruct (Z.eqb_spec f Z_FINISH) as [Ef|N]; cbn [andb]; [|left; reflexivity].
    destruct ((zlen (zs_in (d_strm s6)) =? 0) && (len =? lf));
      [right; split; [reflexivity | exact Ef] | left; reflexivity]. }
  injection E as <- <-.
  match goal with |- context [flush_pending ?X] => set (s7 := X) end.
  destruct (fp_parts s7) as (FL & FI & FS & _).
  assert (C7 : rkC (flush_pending s7) = rkC s6 - len /\ rkI (flush_pending s7)).
  { unfold rkC, rkI. rewrite FL, FI, FS. unfold s7. kvs. rewrite (proj1 (tsb_parts _ _ _ _)).
    split; [unfold lf in *; lia | repeat split; unfold lf in *; lia]. }
  destruct C7 as (C7 & I7).
  destruct Hlast as [-> | (-> & Hf)].
  - left. split; [reflexivity|]. apply rk_less. intros _. split; [exact I7|].
    destruct Hl as [Hl | (Hl & _)]; [lia | discriminate Hl].
  - right. split; [reflexivity|]. split; [exact Hf|]. intros _. split; [exact I7 | lia].
Qed.

Lemma dst_tail_spec : forall f g s3 bs t', rkI s3 -> SV s3 ->
  ls_strstart (d_ls s3) <= ls_windowsize (d_ls s3) -> 8 <= dg_pending_buf_size g -> 1 <= dg_w_size g ->
  dst_tail f g s3 = (bs, t') ->
  (bs = BlockDone /\ f <> Z_NO_FLUSH /\ f <> Z_FINISH /\ RK s3 t')
  \/ (bs = NeedMore /\ RK s3 t') \/ (bs = FinishStarted /\ f = Z_FINISH /\ RK0 s3 t').
Proof.
  intros f g s3 bs t' Is Vs Hss Hp Hw E. rewrite dst_tail_split in E.
  destruct (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb f Z_FINISH) && _ && _) eqn:E0.
  - injection E as <- <-. left. apply andb_prop in E0. destruct E0 as (E0 & _). apply andb_prop in E0.
    destruct E0 as (E0 & _). apply andb_prop in E0. destruct E0 as (E1 & E2).
    apply negb_true_iff, Z.eqb_neq in E1. apply negb_true_iff, Z.eqb_neq in E2.
    split; [reflexivity|]. split; [exact E1|]. split; [exact E2 | apply rk_refl].
  - right.
    destruct (tr_s4_spec g s3 Hw Hss) as (R4 & C4 & Hb & Hb0 & In4 & Cf4 & Wr4 & Tb4 & Ts4).
    set (s4 := tr_s4 g s3) in *.
    set (hb := snd (fst (tr_p g s3))) in *.
    assert (Hh : 0 <= tr_have s4 hb <= zlen (zs_in (d_strm s4)))
      by (unfold tr_have; rewrite zmin_min'; pose proof (zlen_nn (zs_in (d_strm s4))); lia).
    destruct (tr_s5_spec g s4 (tr_have s4 hb) Hh) as (I5 & C5 & T5 & D5 & Cf5 & Wr5).
    set (s5 := tr_s5 g s4 (tr_have s4 hb)) in *.
    destruct (highwater_parts s5) as (RH & _ & _ & _ & _ & _ & TH).
    assert (I4 : rkI s4) by (destruct (R4 Is) as (I & _); exact I).
    assert (R5 : RK s3 (dst_highwater s5)).
    { apply (rk_trans _ s5); [|exact RH]. apply (rk_trans _ s4); [exact R4|].
      intros Ia. split; [exact (I5 Ia)|]. split; [lia|]. right. split; [exact T5|].
      unfold rkV. rewrite D5. intros V; exact V. }
    assert (I6 : rkI (dst_highwater s5)) by (destruct (R5 Is) as (I & _); exact I).
    assert (V6 : SV (dst_highwater s5)) by (unfold SV; rewrite TH, D5, Tb4; exact Vs).
    destruct (tr_emit_spec f g (dst_highwater s5) bs t' I6 V6 Hp Hw E) as [(-> & R) | (-> & Hf & R)].
    + left. split; [reflexivity | exact (rk_trans _ _ _ R5 R)].
    + right. split; [reflexivity|]. split; [exact Hf|]. exact (rk0_trans _ _ _ (rk0_of _ _ R5) R).
Qed.

(** ** 6. deflate_stored *)

Theorem deflate_stored_fn : forall f s bs s', rkI s -> SV s ->
  1 <= dg_w_size (d_cfg s) -> dg_w_size (d_cfg s) <= ls_windowsize (d_ls s) ->
  8 <= dg_pending_buf_size (d_cfg s) -> ls_strstart (d_ls s) <= ls_windowsize (d_ls s) ->
  deflate_stored f s = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s bs s' Is Vs Hw Hwsz Hp Hss E. unfold deflate_stored in E. cbv zeta in E.
  set (mb := zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) in E.
  assert (Hmb : 1 <= mb) by (unfold mb; rewrite zmin_min'; lia).
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s) as [last0 s1] eqn:El.
  cbn [fst snd] in E.
  destruct (dst_loop_spec _ _ _ _ _ _ Hmb Is Vs El) as (I1 & V1 & S1 & W1 & C1 & Wr1 & N1 & H1).
  destruct (win_update_spec (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1 Hw
              ltac:(lia) ltac:(lia) ltac:(lia)) as (R3 & S3 & W3 & C3 & Wr3 & In3 & V3).
  set (s3 := dst_highwater (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1))
    in *.
  destruct H1 as [(-> & R1) | (-> & Hf & R1)].
  - change (negb (0 =? 0)) with false in E. cbv iota in E.
    assert (I3 : rkI s3) by (destruct (R3 I1) as (I & _); exact I).
    destruct (dst_tail_spec f (d_cfg s) s3 bs s' I3 (V3 V1) S3 Hp Hw E)
      as [(-> & N0 & N4 & R) | [(-> & R) | (-> & Hf & R)]].
    + left. split; [right; split; [reflexivity | split; [exact N0 | exact N4]]|].
      exact (rk_trans _ _ _ R1 (rk_trans _ _ _ R3 R)).
    + left. split; [left; reflexivity|]. exact (rk_trans _ _ _ R1 (rk_trans _ _ _ R3 R)).
    + right. split; [exact Hf|]. split; [left; reflexivity|].
      exact (rk0_trans _ _ _ (rk0_of _ _ R1) (rk0_trans _ _ _ (rk0_of _ _ R3) R)).
  - change (negb (1 =? 0)) with true in E. cbv iota in E. injection E as <- <-.
    right. split; [exact Hf|]. split; [right; reflexivity|].
    exact (rk0_trans _ _ _ R1 (rk0_of _ _ R3)).
Qed.

