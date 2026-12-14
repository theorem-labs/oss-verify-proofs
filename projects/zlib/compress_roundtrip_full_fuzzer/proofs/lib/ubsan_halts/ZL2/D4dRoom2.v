(** * ZL2.D4dRoom2 —        D4d: [OI] through deflate_stored and dispatch.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    deflate_stored's copy loop writes its header through the queue (drained whole: the room covers it) and its data
    straight to the output, paying each byte from the room; its tail writes through the queue.  From a state with
    an empty queue, the bit count in 0..16 and [rkI]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1L0Step ubsan_halts.J2M1.M1L0QuietW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M2.M2L0Step plain_halts.J2M2.M2L0Trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_halts.ZL2.D4dCall plain_halts.ZL2.D4dRoom.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Writes straight to the output, and the reader *)

Lemma oi_copy : forall a s dat n, OI a s -> zlen dat = n -> 0 <= n ->
  (0 <= zs_availout (d_strm a) -> n <= zs_availout (d_strm s)) ->
  OI a (setD_strm (setZ_out (zs_out (d_strm s) ++ dat)
                    (setZ_availout (zs_availout (d_strm s) - n)
                      (setZ_totalout (zs_totalout (d_strm s) + n) (d_strm s)))) s).
Proof.
  intros a s dat n ((m & M) & (k & K) & R) Hl Hn Hr.
  split; [exists (m ++ dat); cbn [d_strm setD_strm zs_out setZ_out setZ_availout setZ_totalout];
          rewrite M, app_assoc; reflexivity|].
  split; [exists k; cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout]; exact K|].
  cbn [d_strm setD_strm zs_out zs_availout setZ_out setZ_availout setZ_totalout].
  intros Ha. destruct (R Ha) as (A1 & A2 & A3). pose proof (Hr Ha). rewrite zlen_app_. lia.
Qed.

Lemma oi_rb : forall a b w n, OI a b -> OI a (setD_strm (snd (read_buf w n (d_strm b))) b).
Proof.
  intros a b w n H. apply (oi_trans _ b); [exact H|].
  destruct (rb_out' w n (d_strm b)) as (O & A).
  apply (oi_strm_rb b _ (rb_suffix w n (d_strm b)) O A). reflexivity.
Qed.

Lemma oi_copy_rb : forall a s w n, OI a s -> zlen (fst (read_buf w n (d_strm s))) = n -> 0 <= n ->
  (0 <= zs_availout (d_strm a) -> n <= zs_availout (d_strm s)) ->
  OI a (setD_strm (setZ_out (zs_out (snd (read_buf w n (d_strm s))) ++ fst (read_buf w n (d_strm s)))
          (setZ_availout (zs_availout (snd (read_buf w n (d_strm s))) - n)
            (setZ_totalout (zs_totalout (snd (read_buf w n (d_strm s))) + n) (snd (read_buf w n (d_strm s)))))) s).
Proof.
  intros a s w n ((m & M) & (k & K) & R) Hl Hn Hr.
  destruct (rb_out' w n (d_strm s)) as (O & A). destruct (rb_suffix w n (d_strm s)) as (k2 & K2).
  split; [exists (m ++ fst (read_buf w n (d_strm s))); cbn [d_strm setD_strm zs_out setZ_out setZ_availout setZ_totalout];
          rewrite O, M, app_assoc; reflexivity|].
  split; [exists (k ++ k2); cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout];
          rewrite K, K2, app_assoc; reflexivity|].
  cbn [d_strm setD_strm zs_out zs_availout setZ_out setZ_availout setZ_totalout].
  intros Ha. destruct (R Ha) as (A1 & A2 & A3). pose proof (Hr Ha). rewrite zlen_app_, O, A. lia.
Qed.

Lemma rb_in_len : forall w n st, zlen (zs_in (snd (read_buf w n st))) + zlen (fst (read_buf w n st)) = zlen (zs_in st).
Proof. intros w n st. exact (proj1 (rb_len w n st)). Qed.

(** ** 2. One trip of the copy loop *)

Definition QE (s : DSt) : Prop := bw_out (ts_bw (d_ts s)) = [] /\ 0 <= bw_valid (ts_bw (d_ts s)) <= 16.

Lemma dst_step_oi : forall f mb s brk last s', rkI s -> QE s -> dst_step f mb s = (brk, last, s') -> OI s s' /\ QE s'.
Proof.
  intros f mb s brk last s' (I1 & I2 & I3) (Hq & Hvr) E.
  unfold dst_step in E. cbv zeta in E.
  set (have0 := Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3) in E.
  assert (Hh56 : 5 <= have0 <= 7)
    by (unfold have0; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) have0) as [Hlt|Hge].
  { injection E as _ _ <-. split; [apply oi_refl | split; assumption]. }
  cbv iota in E. rewrite !zmin_min' in E.
  set (left0 := ls_strstart (d_ls s) - ls_blockstart (d_ls s)) in E.
  set (avail := zlen (zs_in (d_strm s))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm s) - have0))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail; apply zlen_nn).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= left0 + avail /\ len0 <= zs_availout (d_strm s) - have0) by (unfold len0, MAX_STORED; lia).
  match type of E with context [if ?c then (true, 0, s) else _] => destruct c end.
  { injection E as _ _ <-. split; [apply oi_refl | split; assumption]. }
  set (last0 := if (f =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  pose proof (M2L0Step.st_hdr_len last0 (d_ts s) Hq Hvr) as Hhl. fold have0 in Hhl.
  destruct (M2L0Step.st_hdr_vb [] 0 last0 (d_ts s)) as (Vh & Bh).
  set (P := patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 last0 (d_ts s))))) in E.
  assert (HPl : zlen P = have0).
  { unfold P, zlen. rewrite M2L0Trip.patch_len4_len; [unfold zlen in Hhl; exact Hhl|]. unfold zlen in Hhl. lia. }
  set (ts2 := set_bw {| bw_out := P;
                        bw_buf := bw_buf (ts_bw (tr_stored_block [] 0 last0 (d_ts s)));
                        bw_valid := bw_valid (ts_bw (tr_stored_block [] 0 last0 (d_ts s))) |}
                      (tr_stored_block [] 0 last0 (d_ts s))) in E.
  assert (Ets2 : ts_bw ts2 = mkBW P 0 0) by (unfold ts2; cbn [ts_bw set_bw]; rewrite Vh, Bh; reflexivity).
  set (u1 := setD_ts ts2 s) in E.
  assert (Hv1 : bw_valid (ts_bw (d_ts u1)) = 0) by (unfold u1; cbn [d_ts setD_ts]; rewrite Ets2; reflexivity).
  assert (Hz5 : zlen (bw_out (ts_bw (d_ts u1))) <= zs_availout (d_strm u1)).
  { unfold u1. cbn [d_ts d_strm setD_ts]. rewrite Ets2. cbn [bw_out]. lia. }
  destruct (M1L0Step.fp_all u1 Hv1 Hz5) as (O1 & Q1 & A1).
  set (s1 := flush_pending u1) in E, O1, Q1, A1.
  change (d_strm u1) with (d_strm s) in O1, A1. change (d_ts u1) with ts2 in O1, A1. rewrite Ets2 in O1, A1.
  cbn [bw_out] in O1, A1. rewrite HPl in A1.
  assert (OI1 : OI s s1).
  { split; [exists P; exact O1|]. split; [exists []; unfold s1; rewrite (proj1 (proj2 (fp_parts u1))); reflexivity|].
    intros Ha. rewrite O1, A1, zlen_app_. lia. }
  assert (QE1 : forall x, ts_bw (d_ts x) = ts_bw (d_ts s1) -> QE x).
  { intros x Ex. unfold QE. rewrite Ex. split; [exact Q1|].
    assert (V1 : bw_valid (ts_bw (d_ts s1)) = 0).
    { unfold s1. rewrite fp_valid. unfold bw_flush. rewrite Hv1. exact Hv1. }
    lia. }
  assert (In1 : zs_in (d_strm s1) = zs_in (d_strm s)) by (unfold s1; exact (proj1 (proj2 (fp_parts u1)))).
  set (left := Z.min left0 len0) in E.
  assert (Hlf : 0 <= left <= len0 /\ left <= left0) by (unfold left; lia).
  injection E as _ _ <-.
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - destruct (Z.eqb_spec len0 0) as [EN|EN]; cbv iota; [split; [exact OI1 | apply QE1; reflexivity]|].
    split; [|apply QE1; reflexivity].
    apply oi_copy_rb; [exact OI1 | | lia |].
    + apply rb_exact; [lia|]. rewrite In1. unfold avail in Hlen0. lia.
    + intros _. rewrite A1. lia.
  - assert (Hwt : zlen (win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left) = left)
      by (apply M1L0QuietW.wt_len; lia).
    assert (OI2 : OI s (setD_ls (setL_blockstart (ls_blockstart (d_ls s1) + left) (d_ls s1))
                          (setD_strm (setZ_out (zs_out (d_strm s1) ++ win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left)
                                       (setZ_availout (zs_availout (d_strm s1) - left)
                                         (setZ_totalout (zs_totalout (d_strm s1) + left) (d_strm s1)))) s1))).
    { apply oi_setls. apply oi_copy; [exact OI1 | exact Hwt | lia | intros _; lia]. }
    destruct (Z.eqb_spec (len0 - left) 0) as [EN|EN]; cbv iota; [split; [exact OI2 | apply QE1; reflexivity]|].
    split; [|apply QE1; reflexivity].
    apply oi_copy_rb; [exact OI2 | | lia |].
    + apply rb_exact; [lia|]. cbn [d_strm d_ls setD_ls setD_strm zs_in setZ_out setZ_availout setZ_totalout].
      rewrite In1. unfold avail, left in *. lia.
    + intros _. cbn [d_strm setD_ls setD_strm zs_availout setZ_out setZ_availout setZ_totalout]. rewrite A1.
      unfold left in *. lia.
Qed.

(** ** 3. The loop, the bookkeeping, the tail, deflate_stored *)

Lemma dst_loop_oi : forall n f mb s last s', 1 <= mb -> rkI s -> QE s -> dst_loop n f mb s = (last, s') -> OI s s'.
Proof.
  induction n as [|n IH]; intros f mb s last s' Hmb Is Qs E; cbn [dst_loop] in E; [injection E as _ <-; apply oi_refl|].
  destruct (dst_step f mb s) as [[brk l1] s1] eqn:Es.
  destruct (dst_step_oi f mb s brk l1 s1 Is Qs Es) as (O1 & Q1).
  destruct brk; [injection E as _ <-; exact O1|].
  assert (I1 : rkI s1).
  { destruct Qs as (_ & V). destruct (dst_step_spec f mb s false l1 s1 Hmb Is V Es) as [(N & _) | (_ & _ & I & _)];
      [discriminate N | exact I]. }
  destruct (Z.eqb l1 0); [|injection E as _ <-; exact O1].
  exact (oi_trans _ _ _ O1 (IH f mb s1 last s' Hmb I1 Q1 E)).
Qed.

Ltac oi_build2 :=
  repeat match goal with
  | |- OI _ (setD_ls _ _) => apply oi_setls
  | |- OI _ (setD_ts _ _) => apply oi_setts
  | |- OI _ (setD_strm (snd (read_buf _ _ (d_strm _))) _) => apply oi_rb
  | |- OI _ (flush_pending _) => apply oi_fp
  | |- OI _ (if _ then _ else _) => apply oi_ite
  | |- OI ?a ?a => apply oi_refl
  end.

Lemma dst_tail_oi : forall f g s, OI s (snd (dst_tail f g s)).
Proof.
  intros f g s. rewrite dst_tail_split.
  destruct (_ && _ && _ && _); cbn [snd]; [apply oi_refl|].
  unfold tr_emit. cbv zeta.
  repeat match goal with |- OI _ (snd (if ?c then _ else _)) => destruct c end; cbn [snd].
  all: unfold tr_s5, tr_s4, dst_highwater; cbv zeta; oi_build2.
Qed.

Lemma win_hw_oi : forall g used s, OI s (dst_highwater (dst_win_update g used s)).
Proof.
  intros g used s. unfold dst_highwater, dst_win_update. cbv zeta. oi_build2.
Qed.

Theorem deflate_stored_oi : forall f s bs s', rkI s -> QE s ->
  1 <= dg_w_size (d_cfg s) -> 6 <= dg_pending_buf_size (d_cfg s) ->
  deflate_stored f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' Is Qs Hw Hp E. unfold deflate_stored in E. cbv zeta in E.
  set (mb := zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) in E.
  assert (Hmb : 1 <= mb) by (unfold mb; rewrite zmin_min'; lia).
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s) as [last0 s1] eqn:El.
  cbn [fst snd] in E.
  pose proof (dst_loop_oi _ _ _ _ _ _ Hmb Is Qs El) as O1.
  pose proof (win_hw_oi (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1) as O3.
  destruct (negb (last0 =? 0)).
  - injection E as _ <-. exact (oi_trans _ _ _ O1 O3).
  - pose proof (dst_tail_oi f (d_cfg s)
                  (dst_highwater (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1)))
      as O4. rewrite E in O4. cbn [snd] in O4.
    exact (oi_trans _ _ _ O1 (oi_trans _ _ _ O3 O4)).
Qed.

Theorem dispatch_oi : forall f s bs s', rkI s -> QE s -> 1 <= dg_w_size (d_cfg s) -> 6 <= dg_pending_buf_size (d_cfg s) ->
  dispatch f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' Is Qs Hw Hp E. unfold dispatch in E. cbv zeta in E.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [exact (deflate_stored_oi f s bs s' Is Qs Hw Hp E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (deflate_huff_oi _ _ _ _ E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (deflate_rle_oi _ _ _ _ E)|].
  destruct (cfg_func (dg_level (d_cfg s))).
  - exact (deflate_stored_oi f s bs s' Is Qs Hw Hp E).
  - exact (deflate_fast_oi _ _ _ _ E).
  - exact (deflate_slow_oi _ _ _ _ E).
Qed.
