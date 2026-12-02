(** * J2M2.M2L0Loop — deflate_stored's copy loop at level 0, over M2's item chain (pc-inflate,           , J2-M2
      level 0)

    - [m2_open0_w]: the open state's body with its witnesses named;
    - [dl2_of_open0]: an open state with a drained queue is the loop's invariant (no block yet);
    - [dst_loop_l2]: the loop keeps [dl2_inv], or ends with the final block ([dl2_fin]), at any flush;
    - the bookkeeping after the loop ([dst_win_update], [dst_highwater]) writes only the window side, insert and
      the match counter ([wu_keep], [hw_ls]), so [dl2_fin] survives it ([dl2_fin_after]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Frame M1L0Session M1L0Dec M1L0Frame
  M1L0Step M1L0Trip M1L0Loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Frame M2L0Session M2L0View M2L0Step M2L0Trip.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition m2_open0_w (wbits : Z) (t : DSt) (fed hdr : list Z) (its : list SItem) (slid : Z) (Ins : Z -> Prop)
  : Prop :=
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (l0_view t)
    /\ pend_ok Ins t
    /\ 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) /\ ls_lookahead (d_ls t) = 0
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg0 (d_cfg t)
    /\ bw_wf (ts_bw (d_ts t))
    /\ DfSnap (d_ts t)
    /\ 0 <= zs_availout (d_strm t)
    /\ 0 <= ts_matches (d_ts t) <= 2
    (* D3 (b) (g-residue): M2L0Session.m2_open0's writer bound *)
    /\ (bw_valid (ts_bw (d_ts t)) <= 13 \/ 2 * dg_w_size (d_cfg t) <= dg_pending_buf_size (d_cfg t)).

Lemma m2_open0_w_iff : forall wbits t fed,
  m2_open0 wbits t fed <-> exists hdr its slid Ins, m2_open0_w wbits t fed hdr its slid Ins.
Proof. intros wbits t fed. unfold m2_open0, m2_open0_w. reflexivity. Qed.

Lemma cfg0_level : forall g, m1_cfg0 g -> dg_level g = 0.
Proof. intros g (_ & L & _). exact L. Qed.

Lemma open0_w_wf : forall wbits t fed hdr its slid Ins, m2_open0_w wbits t fed hdr its slid Ins ->
  bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t fed hdr its slid Ins (Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv
                                       & Hsnap & Hao & Hm & Hbv).
  exact Hv.
Qed.

Lemma dl2_of_open0 : forall wbits t fed hdr its slid Ins, m2_open0_w wbits t fed hdr its slid Ins ->
  bw_out (ts_bw (d_ts t)) = [] ->
  dl2_inv wbits fed (d_strm t) t hdr its (slid + ls_blockstart (d_ls t)) slid [] t.
Proof.
  intros wbits t fed hdr its slid Ins Hw0 Hq.
  pose proof (open0_w_wf _ _ _ _ _ _ _ Hw0) as Hwf.
  destruct Hw0 as (Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv & Hsnap & Hao & Hm & Hbv).
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg) HD) as (_ & _ & Hwin & Hck & _).
  constructor.
  - exact Hh.
  - exact Hst.
  - exact Hw.
  - exact Hcfg.
  - cbn [map]. rewrite app_nil_r. exact HC.
  - exact Hq.
  - exact Hv.
  - constructor.
  - exact Hwin.
  - exists []. rewrite !app_nil_r. split; [reflexivity|]. split; [cbn [concat]; rewrite ?app_nil_r; reflexivity|].
    left; reflexivity.
  - pose proof (wi_slid _ _ _ _ Hwin). lia.
  - exact Hbs.
  - exact Hla.
  - exact (wi_totin _ _ _ _ Hwin).
  - exact (wi_bytes _ _ _ _ Hwin).
  - exact (wi_inbytes _ _ _ _ Hwin).
  - exact Hck.
  - exact Hfed.
  - exact Hao.
  - symmetry. apply setL_blockstart_eta.
  - apply ts_same_refl.
  - reflexivity.
  - reflexivity.
Qed.

(* D3 (b) (g-residue): at any min_block [mb] > 0 (was 32768) *)
Theorem dst_loop_l2 : forall fuel wbits fed st0 t0 hdr its0 p0 slid blks flush mb t last t',
  0 < mb -> dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks t ->
  dst_loop fuel flush mb t = (last, t') ->
  (last = 0 /\ exists blks', dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks' t')
  \/ (last = 1 /\ flush = Z_FINISH /\ bw_out (ts_bw (d_ts t')) = []
      /\ exists blks' fin, dl2_fin wbits fed st0 t0 hdr its0 p0 blks' fin t').
Proof.
  induction fuel as [|f IH]; intros wbits fed st0 t0 hdr its0 p0 slid blks flush mb t last t' Hmb Hi E.
  - cbn [dst_loop] in E. injection E as <- <-. left. split; [reflexivity | exists blks; exact Hi].
  - cbn [dst_loop] in E.
    destruct (dst_step flush mb t) as [[brk l1] t1] eqn:Es.
    destruct (dst_step_l2 wbits fed st0 t0 hdr its0 p0 slid blks flush mb t brk l1 t1 Hmb Hi Es)
      as [(-> & -> & ->) | [(-> & -> & dat & Hi1) | (-> & -> & Ef & Hq1 & dat & Hf1)]].
    + injection E as <- <-. left. split; [reflexivity | exists blks; exact Hi].
    + change (Z.eqb 0 0) with true in E. cbv iota in E.
      exact (IH wbits fed st0 t0 hdr its0 p0 slid (blks ++ [dat]) flush mb t1 last t' Hmb Hi1 E).
    + change (Z.eqb 1 0) with false in E. cbv iota in E. injection E as <- <-.
      right. split; [reflexivity|]. split; [exact Ef|]. split; [exact Hq1 | exists blks, dat; exact Hf1].
Qed.

(** D3 (b) (g-residue): a trip either breaks with the state unchanged or ends with a stored block drained, so the
    writer then holds 0 bits; the loop never adds bits to the writer. *)
Lemma dst_step_valid : forall flush mb s,
  bw_valid (ts_bw (d_ts (snd (dst_step flush mb s)))) = 0 \/ snd (dst_step flush mb s) = s.
Proof.
  intros flush mb s. unfold dst_step. cbv zeta.
  do 2 (match goal with |- context [if ?c then (true, 0, s) else _] => destruct c end; [right; reflexivity|]).
  left. cbn [snd].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [d_ts setD_strm setD_ls]; unfold flush_pending; cbv zeta;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma dst_loop_valid : forall fuel flush mb s, 0 <= bw_valid (ts_bw (d_ts s)) ->
  bw_valid (ts_bw (d_ts (snd (dst_loop fuel flush mb s)))) <= bw_valid (ts_bw (d_ts s)).
Proof.
  induction fuel as [|f IH]; intros flush mb s H; [cbn [dst_loop snd]; lia|].
  cbn [dst_loop]. pose proof (dst_step_valid flush mb s) as V.
  destruct (dst_step flush mb s) as [[brk l1] s1]. cbn [snd] in V.
  destruct brk.
  - cbn [snd]. destruct V as [V|V]; [lia | rewrite V; lia].
  - destruct (Z.eqb l1 0).
    + destruct V as [V|V].
      * pose proof (IH flush mb s1 ltac:(lia)). lia.
      * subst s1. apply IH. exact H.
    + cbn [snd]. destruct V as [V|V]; [lia | rewrite V; lia].
Qed.

(** ** The bookkeeping after the loop *)

Lemma wu_keep : forall g used s,
  ls_prev (d_ls (dst_win_update g used s)) = ls_prev (d_ls s)
  /\ ls_head (d_ls (dst_win_update g used s)) = ls_head (d_ls s)
  /\ ls_insh (d_ls (dst_win_update g used s)) = ls_insh (d_ls s)
  /\ ls_matchavail (d_ls (dst_win_update g used s)) = ls_matchavail (d_ls s)
  /\ ls_matchlen (d_ls (dst_win_update g used s)) = ls_matchlen (d_ls s)
  /\ ls_prevlen (d_ls (dst_win_update g used s)) = ls_prevlen (d_ls s)
  /\ ls_windowsize (d_ls (dst_win_update g used s)) = ls_windowsize (d_ls s)
  /\ d_lastflush (dst_win_update g used s) = d_lastflush s.
Proof.
  intros g used s. unfold dst_win_update. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

Lemma wu_ts : forall g used s, ts_same (d_ts s) (d_ts (dst_win_update g used s)).
Proof.
  intros g used s. unfold dst_win_update. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [d_ts setD_ts setD_ls]; first [apply ts_same_refl | apply ts_same_matches].
Qed.

Lemma hw_ls : forall s, d_ls (dst_highwater s)
  = setL_highwater (if ls_highwater (d_ls s) <? ls_strstart (d_ls s) then ls_strstart (d_ls s)
                    else ls_highwater (d_ls s)) (d_ls s).
Proof.
  intros s. unfold dst_highwater. destruct (ls_highwater (d_ls s) <? ls_strstart (d_ls s)); [reflexivity|].
  destruct (d_ls s). reflexivity.
Qed.

Lemma hw_rest : forall s, d_ts (dst_highwater s) = d_ts s /\ d_strm (dst_highwater s) = d_strm s
  /\ d_cfg (dst_highwater s) = d_cfg s /\ d_status (dst_highwater s) = d_status s
  /\ d_wrap (dst_highwater s) = d_wrap s /\ d_lastflush (dst_highwater s) = d_lastflush s.
Proof.
  intros s. unfold dst_highwater. destruct (ls_highwater (d_ls s) <? ls_strstart (d_ls s)); repeat split.
Qed.

Lemma dl2_fin_frame : forall wbits fed st0 t0 hdr its0 p0 blks fin t t',
  dl2_fin wbits fed st0 t0 hdr its0 p0 blks fin t ->
  d_strm t' = d_strm t -> ts_bw (d_ts t') = ts_bw (d_ts t) -> d_cfg t' = d_cfg t -> d_status t' = d_status t ->
  d_wrap t' = d_wrap t -> ls_lookahead (d_ls t') = ls_lookahead (d_ls t) ->
  dl2_fin wbits fed st0 t0 hdr its0 p0 blks fin t'.
Proof.
  intros wbits fed st0 t0 hdr its0 p0 blks fin t t' [A B C D E F G H I J K L M N] Es Eb Ec Est Ew El.
  constructor; rewrite ?Es, ?Eb, ?Ec, ?Est, ?Ew, ?El; assumption.
Qed.

Lemma dl2_fin_after : forall wbits fed st0 t0 hdr its0 p0 blks fin g used t,
  dl2_fin wbits fed st0 t0 hdr its0 p0 blks fin t ->
  dl2_fin wbits fed st0 t0 hdr its0 p0 blks fin (dst_highwater (dst_win_update g used t)).
Proof.
  intros wbits fed st0 t0 hdr its0 p0 blks fin g used t Hf.
  destruct (win_update_frame g used t) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (highwater_frame (dst_win_update g used t)) as (B1 & B2 & B3 & B4 & B5 & B6 & _).
  apply (dl2_fin_frame _ _ _ _ _ _ _ _ _ t _ Hf).
  - rewrite B1, A1. reflexivity.
  - rewrite B2, A2. reflexivity.
  - rewrite B3, A3. reflexivity.
  - rewrite B4, A4. reflexivity.
  - rewrite B5, A5. reflexivity.
  - rewrite B6, A6. reflexivity.
Qed.
