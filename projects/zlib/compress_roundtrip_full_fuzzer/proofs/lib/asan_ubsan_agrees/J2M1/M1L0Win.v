(** * J2M1.M1L0Win — deflate_stored's window bookkeeping after the copy loop, at level 0 (pc-inflate,           )

    [win_update_l0]: from the loop's invariant (the bytes copied straight from the input are all in blocks), the
    window update ([dst_win_update]: refill from the copied bytes, sliding when needed) and [dst_highwater] give
    back level 0's open state with a drained queue: the window again holds the last strstart bytes consumed, and
    nothing is pending (block_start = strstart) once anything was copied. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1L0Session M1L0Dec M1L0Frame
  M1L0Step M1L0Trip M1L0Loop.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. What the update writes, field by field *)

Lemma wu_zero : forall g s, dst_win_update g 0 s = s.
Proof. intros g s. reflexivity. Qed.

Lemma wu_full : forall g used s, used <> 0 -> dg_w_size g <= used ->
  ls_window (d_ls (dst_win_update g used s))
    = win_blit (lastn (dg_w_size g) (zs_done (d_strm s))) 0 (ls_window (d_ls s))
  /\ ls_strstart (d_ls (dst_win_update g used s)) = dg_w_size g
  /\ ls_blockstart (d_ls (dst_win_update g used s)) = dg_w_size g
  /\ ls_lookahead (d_ls (dst_win_update g used s)) = ls_lookahead (d_ls s)
  /\ ls_windowsize (d_ls (dst_win_update g used s)) = ls_windowsize (d_ls s).
Proof.
  intros g used s H0 Hle. unfold dst_win_update. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_le _ _) Hle).
  repeat split; reflexivity.
Qed.

Lemma wu_slide : forall g used s, used <> 0 -> used < dg_w_size g ->
  ls_windowsize (d_ls s) - ls_strstart (d_ls s) <= used ->
  ls_window (d_ls (dst_win_update g used s))
    = win_blit (lastn used (zs_done (d_strm s))) (ls_strstart (d_ls s) - dg_w_size g)
        (win_move 0 (dg_w_size g) (ls_strstart (d_ls s) - dg_w_size g) (ls_window (d_ls s)))
  /\ ls_strstart (d_ls (dst_win_update g used s)) = ls_strstart (d_ls s) - dg_w_size g + used
  /\ ls_blockstart (d_ls (dst_win_update g used s)) = ls_strstart (d_ls s) - dg_w_size g + used
  /\ ls_lookahead (d_ls (dst_win_update g used s)) = ls_lookahead (d_ls s)
  /\ ls_windowsize (d_ls (dst_win_update g used s)) = ls_windowsize (d_ls s).
Proof.
  intros g used s H0 Hlt Hsl. unfold dst_win_update. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_gt _ _) Hlt), (proj2 (Z.leb_le _ _) Hsl).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

Lemma wu_plain : forall g used s, used <> 0 -> used < dg_w_size g ->
  used < ls_windowsize (d_ls s) - ls_strstart (d_ls s) ->
  ls_window (d_ls (dst_win_update g used s))
    = win_blit (lastn used (zs_done (d_strm s))) (ls_strstart (d_ls s)) (ls_window (d_ls s))
  /\ ls_strstart (d_ls (dst_win_update g used s)) = ls_strstart (d_ls s) + used
  /\ ls_blockstart (d_ls (dst_win_update g used s)) = ls_strstart (d_ls s) + used
  /\ ls_lookahead (d_ls (dst_win_update g used s)) = ls_lookahead (d_ls s)
  /\ ls_windowsize (d_ls (dst_win_update g used s)) = ls_windowsize (d_ls s).
Proof.
  intros g used s H0 Hlt Hsl. unfold dst_win_update. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_gt _ _) Hlt), (proj2 (Z.leb_gt _ _) Hsl).
  repeat split; reflexivity.
Qed.

(** ** 2. Lists *)

Lemma nth_app_l : forall (a b : list Z) i, (i < length a)%nat -> nth i (a ++ b) 0 = nth i a 0.
Proof. intros a b i H. apply app_nth1. exact H. Qed.

Lemma nth_app_r : forall (a b : list Z) i, (length a <= i)%nat -> nth i (a ++ b) 0 = nth (i - length a) b 0.
Proof. intros a b i H. apply app_nth2. exact H. Qed.

Lemma nth_lastn : forall k (l : list Z) i, 0 <= k <= zlen l -> 0 <= i ->
  nth (Z.to_nat i) (lastn k l) 0 = nth (Z.to_nat (zlen l - k + i)) l 0.
Proof.
  intros k l i Hk Hi. unfold lastn. rewrite nth_skipn. f_equal; lia.
Qed.

Lemma zlen_lastn : forall k (l : list Z), 0 <= k <= zlen l -> zlen (lastn k l) = k.
Proof. intros k l H. unfold lastn, zlen in *. rewrite length_skipn. lia. Qed.

Lemma zlen_nonneg0 : forall (l : list Z), 0 <= zlen l.
Proof. intros l. unfold zlen. lia. Qed.

(** ** 3. The update *)

(* D3 (b) (g-residue): [g] is the loop state's own configuration (deflate_stored's [d_cfg s], which the copy loop
   keeps: M1L0Loop.dst_loop_cfg), at any level-0 geometry; was [m1_cfg0 g] at gzio's alone. *)
Theorem win_update_l0 : forall wbits fed st0 hdr slid blks t1 g used,
  dl_inv wbits fed st0 hdr slid blks t1 -> d_cfg t1 = g ->
  zs_done st0 ++ zs_in st0 = fed ->
  used = zlen (zs_in st0) - zlen (zs_in (d_strm t1)) ->
  m1_open0 wbits (dst_highwater (dst_win_update g used t1)) fed
  /\ bw_out (ts_bw (d_ts (dst_highwater (dst_win_update g used t1)))) = []
  /\ 0 <= zs_availout (d_strm (dst_highwater (dst_win_update g used t1))).
Proof.
  intros wbits fed st0 hdr slid blks t1 g used Hi Hg Hfed0 Hused.
  destruct Hi as [Hh Hst Hwr Hcfg Hout Hq Hv Hb Hok Hwin Hcp Hbs Hla Htin Hdb Hib Hck Hfed Hao].
  destruct Hcp as (copied & Hdn & Hcat & Hcpd).
  assert (Hcin : copied ++ zs_in (d_strm t1) = zs_in st0).
  { apply (app_inv_head (zs_done st0)). rewrite app_assoc, <- Hdn, Hfed, Hfed0. reflexivity. }
  assert (Hu : used = zlen copied) by (rewrite Hused, <- Hcin, zlen_app0; lia).
  pose proof (zlen_nonneg0 copied) as Hcn. pose proof (zlen_nonneg0 (zs_done st0)) as Hd0n.
  subst g.
  pose proof (cfg0_ws_rng _ Hcfg) as Hws1.
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_slid _ _ _ _ Hwin) as Hslid. pose proof (wi_ss _ _ _ _ Hwin) as Hss.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz. pose proof (wi_win _ _ _ _ Hwin) as Hww.
  pose proof (wi_bytes _ _ _ _ Hwin) as Hb0.
  rewrite Hla in Hroom, Hdn0, Hww. rewrite Z.add_0_r in Hroom, Hdn0.
  destruct (win_update_frame (d_cfg t1) used t1) as (A1 & A2 & A3 & A4 & A5 & A6).
  set (t2 := dst_win_update (d_cfg t1) used t1) in *.
  destruct (highwater_frame t2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  set (t3 := dst_highwater t2) in *.
  assert (Hdn3 : zs_done (d_strm t3) = zs_done st0 ++ copied) by (rewrite B1, A1; exact Hdn).
  split; [|split; [rewrite B2, A2; exact Hq | rewrite B1, A1; exact Hao]].
  (* the common fields *)
  assert (Hcommon : forall slid',
    WinInv (d_cfg t3) slid' (d_ls t3) (d_strm t3) ->
    concat blks = firstn (Z.to_nat (slid' + ls_blockstart (d_ls t3))) (zs_done (d_strm t3)) ->
    0 <= ls_blockstart (d_ls t3) <= ls_strstart (d_ls t3) ->
    m1_open0 wbits t3 fed).
  { intros slid' W C Bs. exists hdr, blks, slid'.
    split; [exact Hh|]. split; [rewrite B4, A4; exact Hst|]. split; [rewrite B5, A5; exact Hwr|].
    split; [rewrite B1, A1, B2, A2, Hq, app_nil_r; exact Hout|].
    split; [rewrite B2, A2; exact Hv|]. split; [rewrite B2, A2; exact Hb|]. split; [exact Hok|].
    split; [exact C|]. split; [exact W|]. split; [exact Bs|]. split; [rewrite B6, A6; exact Hla|].
    split; [rewrite B1, A1; exact Hck|]. split; [rewrite B1, A1; exact Hfed | rewrite B3, A3; exact Hcfg]. }
  assert (Hst3 : zs_totalin (d_strm t3) = zlen (zs_done (d_strm t3))) by (rewrite B1, A1; exact Htin).
  assert (Hdb3 : Forall (fun b => 0 <= b < 256) (zs_done (d_strm t3))) by (rewrite B1, A1; exact Hdb).
  assert (Hib3 : Forall (fun b => 0 <= b < 256) (zs_in (d_strm t3))) by (rewrite B1, A1; exact Hib).
  assert (Cf3 : d_cfg t3 = d_cfg t1) by (rewrite B3, A3; reflexivity).
  destruct (Z.eqb_spec used 0) as [U0|U0].
  - (* nothing copied: the window is the loop entry's *)
    assert (Hc0 : copied = []) by (apply zlen_nil0; lia).
    subst copied. rewrite app_nil_r in Hdn, Hdn3, Hcat.
    assert (Et2 : t2 = t1) by (unfold t2; rewrite U0; reflexivity).
    apply (Hcommon slid).
    + rewrite Cf3. constructor.
      * rewrite B8, Et2. exact Hss.
      * rewrite B6, A6, Hla. lia.
      * rewrite B8, B6, B10, Et2, Hla. lia.
      * rewrite B10, Et2. exact (wi_wsize _ _ _ _ Hwin).
      * exact Hslid.
      * rewrite Hdn3, B6, B8, Et2, Hla. lia.
      * exact Hst3.
      * exact Hdb3.
      * exact Hib3.
      * intros i Hi. rewrite B7, Et2, Hdn3. rewrite B8, B6, Et2, Hla in Hi. apply Hww. lia.
    + rewrite B9, Et2, Hdn3. exact Hcat.
    + rewrite B9, B8, Et2. exact Hbs.
  - assert (Hcne : copied <> []) by (intros E; subst copied; change (zlen (@nil Z)) with 0 in Hu; lia).
    assert (Ebs : ls_blockstart (d_ls t1) = ls_strstart (d_ls t1)) by (destruct Hcpd as [E|E]; [contradiction | exact E]).
    assert (Hall : concat blks = zs_done st0 ++ copied).
    { rewrite Hcat, Ebs, firstn_all2; [reflexivity|]. unfold zlen in Hdn0. lia. }
    assert (Hzd : zlen (zs_done (d_strm t3)) = slid + ls_strstart (d_ls t1) + used)
      by (rewrite Hdn3, zlen_app0, Hu; lia).
    destruct (Z.le_gt_cases (dg_w_size (d_cfg t1)) used) as [Hge|Hlt].
    + (* the whole window from the copied bytes *)
      destruct (wu_full (d_cfg t1) used t1 U0 ltac:(lia)) as (W1 & W2 & W3 & W4 & W5).
      fold t2 in W1, W2, W3, W4, W5.
      apply (Hcommon (zlen (zs_done (d_strm t3)) - dg_w_size (d_cfg t1))).
      * rewrite Cf3. constructor.
        -- rewrite B8, W2. lia.
        -- rewrite B6, W4, Hla. lia.
        -- rewrite B8, B6, B10, W2, W4, W5, Hla, Hwsz. lia.
        -- rewrite B10, W5, Hwsz. reflexivity.
        -- lia.
        -- rewrite B8, B6, W2, W4, Hla. lia.
        -- exact Hst3.
        -- exact Hdb3.
        -- exact Hib3.
        -- intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3, Hdn.
           assert (Hz2 : dg_w_size (d_cfg t1) <= zlen (zs_done st0 ++ copied)) by (rewrite <- Hdn3; lia).
           unfold win_blit. rewrite zlen_lastn by lia.
           destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (0 + dg_w_size (d_cfg t1))); [|lia].
           cbn [andb].
           unfold zlist. rewrite Z.sub_0_r. rewrite nth_lastn by lia. f_equal; lia.
      * rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
        unfold zlen in Hzd |- *. lia.
      * rewrite B9, B8, W3, W2. lia.
    + destruct (Z.le_gt_cases (ls_windowsize (d_ls t1) - ls_strstart (d_ls t1)) used) as [Hsl|Hns].
      * (* slide, then append *)
        destruct (wu_slide (d_cfg t1) used t1 U0 ltac:(lia) Hsl) as (W1 & W2 & W3 & W4 & W5).
        fold t2 in W1, W2, W3, W4, W5.
        apply (Hcommon (slid + dg_w_size (d_cfg t1))).
        -- rewrite Cf3. constructor.
           ++ rewrite B8, W2. lia.
           ++ rewrite B6, W4, Hla. lia.
           ++ rewrite B8, B6, B10, W2, W4, W5, Hla. lia.
           ++ rewrite B10, W5, Hwsz. reflexivity.
           ++ lia.
           ++ rewrite B8, B6, W2, W4, Hla. lia.
           ++ exact Hst3.
           ++ exact Hdb3.
           ++ exact Hib3.
           ++ intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3.
              unfold win_blit, win_move. rewrite Hdn, zlen_lastn by (rewrite zlen_app0, Hu; pose proof (zlen_nonneg0 (zs_done st0)); lia).
              destruct (Z.leb_spec (ls_strstart (d_ls t1) - dg_w_size (d_cfg t1)) i) as [Hi1|Hi1]; cbn [andb].
              ** destruct (Z.ltb_spec i (ls_strstart (d_ls t1) - dg_w_size (d_cfg t1) + used)); [|lia]. cbn [andb].
                 unfold zlist. rewrite nth_lastn by (rewrite ?zlen_app0, ?Hu; pose proof (zlen_nonneg0 (zs_done st0)); lia).
                 rewrite zlen_app0, <- Hu.
                 replace (Z.to_nat (zlen (zs_done st0) + used - used
                                    + (i - (ls_strstart (d_ls t1) - dg_w_size (d_cfg t1)))))
                   with (Z.to_nat (slid + dg_w_size (d_cfg t1) + i)) by lia.
                 reflexivity.
              ** destruct (Z.leb_spec 0 i); [|lia].
                 destruct (Z.ltb_spec i (0 + (ls_strstart (d_ls t1) - dg_w_size (d_cfg t1)))); [|lia]. cbn [andb].
                 rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). f_equal; lia.
        -- rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
           unfold zlen in Hzd |- *. lia.
        -- rewrite B9, B8, W3, W2. lia.
      * (* append in place *)
        destruct (wu_plain (d_cfg t1) used t1 U0 ltac:(lia) Hns) as (W1 & W2 & W3 & W4 & W5).
        fold t2 in W1, W2, W3, W4, W5.
        apply (Hcommon slid).
        -- rewrite Cf3. constructor.
           ++ rewrite B8, W2. lia.
           ++ rewrite B6, W4, Hla. lia.
           ++ rewrite B8, B6, B10, W2, W4, W5, Hla. lia.
           ++ rewrite B10, W5, Hwsz. reflexivity.
           ++ exact Hslid.
           ++ rewrite B8, B6, W2, W4, Hla. lia.
           ++ exact Hst3.
           ++ exact Hdb3.
           ++ exact Hib3.
           ++ intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3.
              unfold win_blit. rewrite Hdn, zlen_lastn by (rewrite zlen_app0, Hu; pose proof (zlen_nonneg0 (zs_done st0)); lia).
              destruct (Z.leb_spec (ls_strstart (d_ls t1)) i) as [Hi1|Hi1]; cbn [andb].
              ** destruct (Z.ltb_spec i (ls_strstart (d_ls t1) + used)); [|lia]. cbn [andb].
                 unfold zlist. rewrite nth_lastn by (rewrite ?zlen_app0, ?Hu; pose proof (zlen_nonneg0 (zs_done st0)); lia).
                 rewrite zlen_app0, <- Hu.
                 replace (Z.to_nat (zlen (zs_done st0) + used - used + (i - ls_strstart (d_ls t1))))
                   with (Z.to_nat (slid + i)) by lia.
                 reflexivity.
              ** rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). reflexivity.
        -- rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
           unfold zlen in Hzd |- *. lia.
        -- rewrite B9, B8, W3, W2. lia.
Qed.
