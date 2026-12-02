(** * J2M1.M1L0Loop — deflate_stored's copy loop at level 0 (pc-inflate,           )

    - [dl_of_open0]: an open state with a drained queue is the loop's invariant (nothing copied yet).
    - [dst_loop_l0]: the loop keeps [dl_inv] (some more blocks), or ends with the final block ([dl_fin]).
    - the window bookkeeping after the loop ([dst_win_update], [dst_highwater]) writes only the window side and
      the match counter, so [dl_fin] survives it ([dl_fin_after]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1L0Session M1L0Dec M1L0Frame
  M1L0Step M1L0Trip.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma dl_of_open0 : forall wbits t fed, m1_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] ->
  0 <= zs_availout (d_strm t) ->
  exists hdr slid blks, dl_inv wbits fed (d_strm t) hdr slid blks t.
Proof.
  intros wbits t fed (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs & Hla & Hck & Hfed
                      & Hcfg) Hq Hao.
  exists hdr, slid, blks. constructor; try assumption.
  - rewrite Hq, app_nil_r in Hout. exact Hout.
  - exists []. rewrite !app_nil_r. split; [reflexivity|]. split; [exact Hcat | left; reflexivity].
  - exact (wi_totin _ _ _ _ Hwin).
  - exact (wi_bytes _ _ _ _ Hwin).
  - exact (wi_inbytes _ _ _ _ Hwin).
Qed.

(* D3 (b) (g-residue): at any min_block [mb] > 0 (was 32768) *)
Theorem dst_loop_l0 : forall fuel wbits fed st0 hdr slid blks flush mb t last t',
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> 0 < mb ->
  dl_inv wbits fed st0 hdr slid blks t ->
  dst_loop fuel flush mb t = (last, t') ->
  (last = 0 /\ exists blks', dl_inv wbits fed st0 hdr slid blks' t')
  \/ (last = 1 /\ flush = Z_FINISH /\ bw_out (ts_bw (d_ts t')) = [] /\ exists blks' fin, dl_fin wbits fed hdr blks' fin t').
Proof.
  induction fuel as [|f IH]; intros wbits fed st0 hdr slid blks flush mb t last t' Hfl Hmb Hi E.
  - cbn [dst_loop] in E. injection E as <- <-. left. split; [reflexivity | exists blks; exact Hi].
  - cbn [dst_loop] in E.
    destruct (dst_step flush mb t) as [[brk l1] t1] eqn:Es.
    destruct (dst_step_l0 wbits fed st0 hdr slid blks flush mb t brk l1 t1 Hfl Hmb Hi Es)
      as [(-> & -> & ->) | [(-> & -> & dat & Hi1) | (-> & -> & Ef & Hq1 & dat & Hf1)]].
    + injection E as <- <-. left. split; [reflexivity | exists blks; exact Hi].
    + change (Z.eqb 0 0) with true in E. cbv iota in E.
      exact (IH wbits fed st0 hdr slid (blks ++ [dat]) flush mb t1 last t' Hfl Hmb Hi1 E).
    + change (Z.eqb 1 0) with false in E. cbv iota in E. injection E as <- <-.
      right. split; [reflexivity|]. split; [exact Ef|]. split; [exact Hq1 | exists blks, dat; exact Hf1].
Qed.

(** D3 (b) (g-residue): the copy loop keeps the configuration (it writes the stream, the writer and block_start). *)
Lemma dst_step_cfg : forall flush mb s, d_cfg (snd (dst_step flush mb s)) = d_cfg s.
Proof.
  intros flush mb s. unfold dst_step. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [snd d_cfg setD_strm setD_ls]; try reflexivity;
    match goal with |- d_cfg (flush_pending ?u) = _ =>
      destruct (flush_pending_frame u) as (_ & Cf & _); rewrite Cf; reflexivity end.
Qed.

Lemma dst_loop_cfg : forall fuel flush mb s, d_cfg (snd (dst_loop fuel flush mb s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush mb s; [reflexivity|].
  cbn [dst_loop]. pose proof (dst_step_cfg flush mb s) as E.
  destruct (dst_step flush mb s) as [[brk l1] s1]. cbn [snd] in E.
  destruct brk; [cbn [snd]; exact E|].
  destruct (Z.eqb l1 0); [rewrite IH; exact E | cbn [snd]; exact E].
Qed.

(** ** The bookkeeping after the loop touches only the window side *)

Lemma win_update_frame : forall g used s,
  d_strm (dst_win_update g used s) = d_strm s /\ ts_bw (d_ts (dst_win_update g used s)) = ts_bw (d_ts s)
  /\ d_cfg (dst_win_update g used s) = d_cfg s /\ d_status (dst_win_update g used s) = d_status s
  /\ d_wrap (dst_win_update g used s) = d_wrap s
  /\ ls_lookahead (d_ls (dst_win_update g used s)) = ls_lookahead (d_ls s).
Proof.
  intros g used s. unfold dst_win_update. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

Lemma highwater_frame : forall s,
  d_strm (dst_highwater s) = d_strm s /\ d_ts (dst_highwater s) = d_ts s
  /\ d_cfg (dst_highwater s) = d_cfg s /\ d_status (dst_highwater s) = d_status s
  /\ d_wrap (dst_highwater s) = d_wrap s
  /\ ls_lookahead (d_ls (dst_highwater s)) = ls_lookahead (d_ls s)
  /\ ls_window (d_ls (dst_highwater s)) = ls_window (d_ls s)
  /\ ls_strstart (d_ls (dst_highwater s)) = ls_strstart (d_ls s)
  /\ ls_blockstart (d_ls (dst_highwater s)) = ls_blockstart (d_ls s)
  /\ ls_windowsize (d_ls (dst_highwater s)) = ls_windowsize (d_ls s).
Proof.
  intros s. unfold dst_highwater.
  destruct (ls_highwater (d_ls s) <? ls_strstart (d_ls s)); repeat split; reflexivity.
Qed.

Lemma dl_fin_frame : forall wbits fed hdr blks fin t t', dl_fin wbits fed hdr blks fin t ->
  d_strm t' = d_strm t -> ts_bw (d_ts t') = ts_bw (d_ts t) -> d_cfg t' = d_cfg t -> d_status t' = d_status t ->
  d_wrap t' = d_wrap t -> ls_lookahead (d_ls t') = ls_lookahead (d_ls t) ->
  dl_fin wbits fed hdr blks fin t'.
Proof.
  intros wbits fed hdr blks fin t t' [A B C D E F G H I J K L M N] Es Eb Ec Est Ew El.
  constructor; rewrite ?Es, ?Eb, ?Ec, ?Est, ?Ew, ?El; assumption.
Qed.

Lemma dl_fin_after : forall wbits fed hdr blks fin g used t, dl_fin wbits fed hdr blks fin t ->
  dl_fin wbits fed hdr blks fin (dst_highwater (dst_win_update g used t)).
Proof.
  intros wbits fed hdr blks fin g used t Hf.
  destruct (win_update_frame g used t) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (highwater_frame (dst_win_update g used t)) as (B1 & B2 & B3 & B4 & B5 & B6 & _).
  apply (dl_fin_frame _ _ _ _ _ t _ Hf).
  - rewrite B1, A1. reflexivity.
  - rewrite B2, A2. reflexivity.
  - rewrite B3, A3. reflexivity.
  - rewrite B4, A4. reflexivity.
  - rewrite B5, A5. reflexivity.
  - rewrite B6, A6. reflexivity.
Qed.
