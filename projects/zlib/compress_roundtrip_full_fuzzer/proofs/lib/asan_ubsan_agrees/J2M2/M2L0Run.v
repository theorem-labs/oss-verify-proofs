(** * J2M2.M2L0Run — deflate_stored from the level-0 open state, at any flush: [M2L0Stored] closed
      (pc-inflate,           , J2-M2 level 0)

    - [closing0_of_fin2]: the copy loop's final block, at FINISH_STATE, is the closing state;
    - [m2l0_stored : M2L0Stored]: the loop ([dst_loop_l2]), the window update ([win_update_l2]) and the tail
      ([dst_tail_l2]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Frame M1L0Session M1L0Frame M1L0Step M1L0Trip
  M1L0Loop M1L0Win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Inv M2L0Session M2L0View M2L0Step M2L0Loop
  M2L0Win M2L0Tail.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma closing0_of_fin2 : forall wbits fed t0 hdr its0 slid Ins blks fin t,
  m2_open0_w wbits t0 fed hdr its0 slid Ins ->
  dl2_fin wbits fed (d_strm t0) t0 hdr its0 (slid + ls_blockstart (d_ls t0)) blks fin t ->
  m2_closing0 wbits (setD_status FINISH_STATE t) fed.
Proof.
  intros wbits fed t0 hdr its0 slid Ins blks fin t Hw0 Hf.
  destruct Hw0 as (Hh0 & Hst0 & Hwr0 & Hev0 & H00 & HC0 & HT0 & HD0 & HP0 & Hbs0 & Hla0 & Hfed0 & Hcfg0 & Hv0 & Hsnap0
                   & Hao0 & Hm0 & _).
  destruct Hf as [Fh Fst Fwr Fcfg Fch Fv Fok Fcat Fla Fin Fdn Ftin Fck Fcf].
  destruct Fch as (b0 & o0 & Hc & Hb).
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg0) HD0) as (_ & _ & Hwin0 & _).
  pose proof (wi_done _ _ _ _ Hwin0) as Hdn0. pose proof (wi_slid _ _ _ _ Hwin0) as Hsl0.
  rewrite Hla0, Z.add_0_r in Hdn0.
  exists hdr, (its0 ++ map SStoredD blks), fin, b0, o0.
  cbn [d_status d_wrap d_ls d_strm d_ts d_cfg setD_status].
  split; [exact Fh|]. split; [reflexivity|]. split; [exact Fwr|]. split; [exact Fla|]. split; [exact Fin|].
  split; [exact Fdn|]. split; [exact Ftin|]. split; [exact Fck|].
  split; [rewrite item_evs_app, item_evs_sd, app_nil_r, Fcf, <- Hfed0; apply m1_evs_ok_append; exact Hev0|].
  split; [rewrite item_evs_app, item_evs_sd, app_nil_r; exact H00|].
  split; [exact Hc|].
  split; [apply Forall_app in Fok; destruct Fok as [_ Fok]; exact (Forall_inv Fok)|].
  split; [exact Hb|].
  split.
  { rewrite <- app_assoc. change [SStoredD fin] with (map SStoredD [fin]). rewrite <- map_app.
    rewrite <- Hfed0.
    apply (tile_after _ _ its0 (blks ++ [fin]) (slid + ls_blockstart (d_ls t0))); [exact HT0 | exact Fok | | |].
    - lia.
    - rewrite Hfed0. pose proof (zlen_nonneg0 fed). lia.
    - rewrite Hfed0, concat_app. cbn [concat]. rewrite app_nil_r.
      unfold zlen. rewrite Nat2Z.id, firstn_all. exact Fcat. }
  split; [exact Fv|].
  rewrite <- Hfed0. apply Forall_app. split; [exact (wi_bytes _ _ _ _ Hwin0) | exact (wi_inbytes _ _ _ _ Hwin0)].
Qed.

Theorem m2l0_stored : M2L0Stored.
Proof.
  intros wbits s fed f bs t' Hw Ho Hf Hq E.
  apply m2_open0_w_iff in Ho. destruct Ho as (hdr & its & slid & Ins & Hw0).
  pose proof Hw0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed0 & Hcfg & Hwf & _).
  (* D3 (b) (g-residue): min_block = min(pending_buf_size - 5, w_size) at any level-0 geometry (was 32768) *)
  unfold deflate_stored in E. cbv zeta in E.
  destruct (cfg0_mb _ Hcfg) as (Hmb & _ & _).
  set (mb := zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) in E, Hmb.
  pose proof (dl2_of_open0 _ _ _ _ _ _ _ Hw0 Hq) as Hi.
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s) as [last0 s1] eqn:El.
  pose proof (dst_loop_valid (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s
                ltac:(pose proof (wf_range _ Hwf); lia)) as Hbv1.
  rewrite El in Hbv1. cbn [fst snd] in E, Hbv1.
  destruct (dst_loop_l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmb Hi El)
    as [(-> & blks1 & Hi1) | (-> & Ef & Hq1 & blks1 & fin & Hf1)].
  - change (negb (0 =? 0)) with false in E. cbv iota in E.
    destruct (win_update_l2 wbits fed s hdr its slid Ins blks1 s1 _ Hw0 Hi1 eq_refl Hbv1) as (Ho3 & Hq3).
    assert (Cf3 : d_cfg (dst_highwater (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1)))
                    s1)) = d_cfg s).
    { destruct (win_update_frame (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1)
        as (_ & _ & A3 & _).
      destruct (highwater_frame (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1))
        as (_ & _ & B3 & _).
      rewrite B3, A3. exact (d2_cf _ _ _ _ _ _ _ _ _ _ Hi1). }
    destruct (dst_tail_l2 wbits fed f (d_cfg s) _ bs t' Hf Cf3 Ho3 Hq3 E)
      as [(-> & Ho') | [(-> & Ho' & Hmk & Hin & Hss) | (-> & Ef & Hc)]].
    + exact Ho'.
    + exact (conj Ho' (conj Hmk (conj Hin Hss))).
    + exact (conj Ef Hc).
  - change (negb (1 =? 0)) with true in E. cbv iota in E. injection E as <- <-.
    split; [exact Ef|]. split.
    + apply (closing0_of_fin2 wbits fed s hdr its slid Ins blks1 fin _ Hw0). apply dl2_fin_after. exact Hf1.
    + match goal with |- bw_out (ts_bw (d_ts (dst_highwater (dst_win_update ?g ?u ?s)))) = [] =>
        destruct (win_update_frame g u s) as (_ & A2 & _);
        destruct (highwater_frame (dst_win_update g u s)) as (_ & B2 & _); rewrite B2, A2; exact Hq1 end.
Qed.
