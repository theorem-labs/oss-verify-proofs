(** * ZL2.D4dTot2 —        D4d, the counters, part 2: deflate_stored and the dispatch.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    D4dTot's [OT] through deflate_stored: the header write and its drain (ot_fp), the copies straight to the output
    from the window and from the input (each adds its length to total_out), the window bookkeeping (no stream change),
    the tail's read (read_buf) and its block (ot_fp).  The bounds are D4dRoom2.dst_step_oi's. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1L0Step ubsan_halts.J2M1.M1L0QuietW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M2.M2L0Step plain_halts.J2M2.M2L0Trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored plain_halts.ZL2.D4dRoom ubsan_halts.ZL2.D4dRoom2 ubsan_halts.ZL2.D4dTot.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma ot_copy : forall a s dat n, OT a s -> zlen dat = n -> 0 <= n ->
  (0 <= zs_availout (d_strm a) -> n <= zs_availout (d_strm s)) ->
  OT a (setD_strm (setZ_out (zs_out (d_strm s) ++ dat)
                    (setZ_availout (zs_availout (d_strm s) - n)
                      (setZ_totalout (zs_totalout (d_strm s) + n) (d_strm s)))) s).
Proof.
  intros a s dat n (O & T) Hl Hn Hr. split; [exact (oi_copy a s dat n O Hl Hn Hr)|].
  intros Ha. destruct (T Ha) as (A1 & B1).
  cbn [d_strm setD_strm zs_out zs_totalout zs_totalin zs_done setZ_out setZ_availout setZ_totalout].
  rewrite zlen_app_. split; lia.
Qed.

Lemma ot_copy_rb : forall a s w n, OT a s -> zlen (fst (read_buf w n (d_strm s))) = n -> 0 <= n ->
  (0 <= zs_availout (d_strm a) -> n <= zs_availout (d_strm s)) ->
  OT a (setD_strm (setZ_out (zs_out (snd (read_buf w n (d_strm s))) ++ fst (read_buf w n (d_strm s)))
          (setZ_availout (zs_availout (snd (read_buf w n (d_strm s))) - n)
            (setZ_totalout (zs_totalout (snd (read_buf w n (d_strm s))) + n) (snd (read_buf w n (d_strm s)))))) s).
Proof.
  intros a s w n (O & T) Hl Hn Hr. split; [exact (oi_copy_rb a s w n O Hl Hn Hr)|].
  intros Ha. destruct (T Ha) as (A1 & B1). destruct (rb_tot w n (d_strm s) Hn) as (Ti & To & Oo).
  cbn [d_strm setD_strm zs_out zs_totalout zs_totalin zs_done setZ_out setZ_availout setZ_totalout].
  rewrite zlen_app_, To, Oo, Hl. split; lia.
Qed.

Lemma ot_rb : forall a b w n, 0 <= n -> OT a b -> OT a (setD_strm (snd (read_buf w n (d_strm b))) b).
Proof.
  intros a b w n Hn H. apply (ot_trans _ b); [exact H|].
  destruct (rb_out' w n (d_strm b)) as (O & A). destruct (rb_tot w n (d_strm b) Hn) as (Ti & To & _).
  apply (ot_strm_rb b _ (rb_suffix w n (d_strm b)) O A To Ti). reflexivity.
Qed.

Lemma dst_step_ot : forall f mb s brk last s', rkI s -> QE s -> dst_step f mb s = (brk, last, s') -> OT s s'.
Proof.
  intros f mb s brk last s' (I1 & I2 & I3) (Hq & Hvr) E.
  unfold dst_step in E. cbv zeta in E.
  set (have0 := Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3) in E.
  assert (Hh56 : 5 <= have0 <= 7)
    by (unfold have0; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) have0) as [Hlt|Hge].
  { injection E as _ _ <-. apply ot_refl. }
  cbv iota in E. rewrite !zmin_min' in E.
  set (left0 := ls_strstart (d_ls s) - ls_blockstart (d_ls s)) in E.
  set (avail := zlen (zs_in (d_strm s))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm s) - have0))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail; apply zlen_nn).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= left0 + avail /\ len0 <= zs_availout (d_strm s) - have0) by (unfold len0, MAX_STORED; lia).
  match type of E with context [if ?c then (true, 0, s) else _] => destruct c end.
  { injection E as _ _ <-. apply ot_refl. }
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
  destruct (M1L0Step.fp_all u1 Hv1 Hz5) as (_ & _ & A1).
  assert (OT1 : OT s (flush_pending u1)) by (apply ot_fp; unfold u1; apply ot_setts; apply ot_refl).
  destruct (fp_parts u1) as (L1 & In1 & _).
  set (s1 := flush_pending u1) in E, A1, OT1, L1, In1.
  change (d_strm u1) with (d_strm s) in A1, In1. change (d_ts u1) with ts2 in A1. rewrite Ets2 in A1.
  cbn [bw_out] in A1. rewrite HPl in A1. change (d_ls u1) with (d_ls s) in L1.
  set (left := Z.min left0 len0) in E.
  assert (Hlf : 0 <= left <= len0 /\ left <= left0) by (unfold left; lia).
  injection E as _ _ <-.
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - destruct (Z.eqb_spec len0 0) as [EN|EN]; cbv iota; [exact OT1|].
    apply ot_copy_rb; [exact OT1 | | lia |].
    + apply rb_exact; [lia|]. rewrite In1. unfold avail in Hlen0. lia.
    + intros _. rewrite A1. lia.
  - assert (Hwt : zlen (win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left) = left)
      by (apply M1L0QuietW.wt_len; lia).
    assert (OT2 : OT s (setD_ls (setL_blockstart (ls_blockstart (d_ls s1) + left) (d_ls s1))
                          (setD_strm (setZ_out (zs_out (d_strm s1) ++ win_take (ls_window (d_ls s1)) (ls_blockstart (d_ls s1)) left)
                                       (setZ_availout (zs_availout (d_strm s1) - left)
                                         (setZ_totalout (zs_totalout (d_strm s1) + left) (d_strm s1)))) s1))).
    { apply ot_setls. apply ot_copy; [exact OT1 | exact Hwt | lia | intros _; lia]. }
    destruct (Z.eqb_spec (len0 - left) 0) as [EN|EN]; cbv iota; [exact OT2|].
    apply ot_copy_rb; [exact OT2 | | lia |].
    + apply rb_exact; [lia|]. cbn [d_strm d_ls setD_ls setD_strm zs_in setZ_out setZ_availout setZ_totalout].
      rewrite In1. unfold avail, left in *. lia.
    + intros _. cbn [d_strm setD_ls setD_strm zs_availout setZ_out setZ_availout setZ_totalout]. rewrite A1.
      unfold left in *. lia.
Qed.

Lemma dst_loop_ot : forall n f mb s last s', 1 <= mb -> rkI s -> QE s -> dst_loop n f mb s = (last, s') -> OT s s'.
Proof.
  induction n as [|n IH]; intros f mb s last s' Hmb Is Qs E; cbn [dst_loop] in E; [injection E as _ <-; apply ot_refl|].
  destruct (dst_step f mb s) as [[brk l1] s1] eqn:Es.
  pose proof (dst_step_ot f mb s brk l1 s1 Is Qs Es) as O1.
  destruct (dst_step_oi f mb s brk l1 s1 Is Qs Es) as (_ & Q1).
  destruct brk; [injection E as _ <-; exact O1|].
  assert (I1 : rkI s1).
  { destruct Qs as (_ & V). destruct (dst_step_spec f mb s false l1 s1 Hmb Is V Es) as [(N & _) | (_ & _ & I & _)];
      [discriminate N | exact I]. }
  destruct (Z.eqb l1 0); [|injection E as _ <-; exact O1].
  exact (ot_trans _ _ _ O1 (IH f mb s1 last s' Hmb I1 Q1 E)).
Qed.

Lemma dst_tail_ot : forall f g s, 1 <= dg_w_size g -> ls_strstart (d_ls s) <= ls_windowsize (d_ls s) ->
  OT s (snd (dst_tail f g s)).
Proof.
  intros f g s Hw Hss. rewrite dst_tail_split.
  destruct (_ && _ && _ && _); cbn [snd]; [apply ot_refl|].
  destruct (tr_s4_spec g s Hw Hss) as (_ & _ & Hb & Hb0 & In4 & _).
  assert (O4 : OT s (tr_s4 g s)) by (unfold tr_s4; cbv zeta; ot_build).
  assert (Hh : 0 <= tr_have (tr_s4 g s) (snd (fst (tr_p g s))))
    by (unfold tr_have; rewrite zmin_min'; pose proof (zlen_nn (zs_in (d_strm (tr_s4 g s)))); lia).
  assert (O5 : OT s (tr_s5 g (tr_s4 g s) (tr_have (tr_s4 g s) (snd (fst (tr_p g s)))))).
  { unfold tr_s5. destruct (Z.eqb _ 0); [exact O4|]. cbv zeta. apply ot_setls. exact (ot_rb _ _ _ _ Hh O4). }
  assert (O6 : OT s (dst_highwater (tr_s5 g (tr_s4 g s) (tr_have (tr_s4 g s) (snd (fst (tr_p g s)))))))
    by (unfold dst_highwater; destruct (Z.ltb _ _); [apply ot_setls|]; exact O5).
  unfold tr_emit. cbv zeta.
  repeat match goal with |- OT _ (snd (if ?c then _ else _)) => destruct c end; cbn [snd]; ot_build; exact O6.
Qed.

Theorem deflate_stored_ot : forall f s bs s', rkI s -> QE s -> 1 <= dg_w_size (d_cfg s) ->
  6 <= dg_pending_buf_size (d_cfg s) -> dg_w_size (d_cfg s) <= ls_windowsize (d_ls s) ->
  ls_strstart (d_ls s) <= ls_windowsize (d_ls s) -> deflate_stored f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Is Qs Hw Hp Hwsz Hss E. unfold deflate_stored in E. cbv zeta in E.
  set (mb := zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) in E.
  assert (Hmb : 1 <= mb) by (unfold mb; rewrite zmin_min'; lia).
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s) as [last0 s1] eqn:El.
  cbn [fst snd] in E.
  pose proof (dst_loop_ot _ _ _ _ _ _ Hmb Is Qs El) as O1.
  pose proof Qs as (Hq & Vs).
  destruct (dst_loop_spec _ _ _ _ _ _ Hmb Is Vs El) as (I1 & V1 & S1 & W1 & C1 & Wr1 & N1 & _).
  set (used := zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) in E.
  assert (O3 : OT s1 (dst_highwater (dst_win_update (d_cfg s) used s1))).
  { unfold dst_highwater, dst_win_update. cbv zeta. ot_build. }
  destruct (win_update_spec (d_cfg s) used s1 Hw ltac:(lia) ltac:(unfold used; lia) ltac:(lia))
    as (_ & S3 & W3 & C3 & _).
  destruct (negb (last0 =? 0)).
  - injection E as _ <-. exact (ot_trans _ _ _ O1 O3).
  - pose proof (dst_tail_ot f (d_cfg s) (dst_highwater (dst_win_update (d_cfg s) used s1)) Hw S3) as O4.
    rewrite E in O4. cbn [snd] in O4. exact (ot_trans _ _ _ O1 (ot_trans _ _ _ O3 O4)).
Qed.

Theorem dispatch_ot : forall f s bs s', rkI s -> QE s -> 1 <= dg_w_size (d_cfg s) -> 6 <= dg_pending_buf_size (d_cfg s) ->
  dg_w_size (d_cfg s) <= ls_windowsize (d_ls s) -> ls_strstart (d_ls s) <= ls_windowsize (d_ls s) ->
  dispatch f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Is Qs Hw Hp Hwsz Hss E. unfold dispatch in E. cbv zeta in E.
  assert (Hw0 : 0 <= dg_w_size (d_cfg s)) by lia.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [exact (deflate_stored_ot f s bs s' Is Qs Hw Hp Hwsz Hss E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (deflate_huff_ot _ _ _ _ Hw0 E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (deflate_rle_ot _ _ _ _ Hw0 E)|].
  destruct (cfg_func (dg_level (d_cfg s))).
  - exact (deflate_stored_ot f s bs s' Is Qs Hw Hp Hwsz Hss E).
  - exact (deflate_fast_ot _ _ _ _ Hw0 E).
  - exact (deflate_slow_ot _ _ _ _ Hw0 E).
Qed.
