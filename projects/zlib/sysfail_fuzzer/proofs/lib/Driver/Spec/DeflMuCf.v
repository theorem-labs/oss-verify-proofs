(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvFast DeflInvSlow2 DeflInvHuff DeflInvRle DeflInvStored DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuLz DeflMuHrs.
Local Open Scope Z_scope.

 
Lemma rcf_stored : forall s f, ds_level s = 0 -> run_compress_func s f = deflate_stored s f.
Proof. intros s f L. unfold run_compress_func. rewrite L. reflexivity. Qed.

Lemma rcf_huff : forall s f, ds_level s <> 0 -> ds_strategy s = Z_HUFFMAN_ONLY -> run_compress_func s f = deflate_huff s f.
Proof.
  intros s f L G. unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) L), G. reflexivity.
Qed.

Lemma rcf_rle : forall s f, ds_level s <> 0 -> ds_strategy s <> Z_HUFFMAN_ONLY -> ds_strategy s = Z_RLE ->
  run_compress_func s f = deflate_rle s f.
Proof.
  intros s f L G1 G2. unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) L), (proj2 (Z.eqb_neq _ _) G1), G2.
  reflexivity.
Qed.

Lemma rcf_fast : forall s f, ds_level s <> 0 -> lz_strat s -> ds_level s <= 3 -> run_compress_func s f = deflate_fast s f.
Proof.
  intros s f L [G1 G2] L3. unfold run_compress_func.
  rewrite (proj2 (Z.eqb_neq _ _) L), (proj2 (Z.eqb_neq _ _) G1), (proj2 (Z.eqb_neq _ _) G2), (proj2 (Z.leb_le _ _) L3).
  reflexivity.
Qed.

Lemma rcf_slow : forall s f, ds_level s <> 0 -> lz_strat s -> 3 < ds_level s -> run_compress_func s f = deflate_slow s f.
Proof.
  intros s f L [G1 G2] L3. unfold run_compress_func.
  rewrite (proj2 (Z.eqb_neq _ _) L), (proj2 (Z.eqb_neq _ _) G1), (proj2 (Z.eqb_neq _ _) G2), (proj2 (Z.leb_gt _ _) L3).
  reflexivity.
Qed.

 
Lemma mu_beta_ai0 : forall s1, mu_beta s1 = 0 -> ds_lookahead s1 = 0 -> ds_match_available s1 = 0 -> ds_sym_next s1 = 0 ->
  ds_level s1 <> 0 -> cs_avail_in (ds_strm s1) = 0.
Proof.
  intros s1 M L A N Z0. unfold mu_beta in M. rewrite L, A, N, (proj2 (Z.eqb_neq _ _) Z0) in M.
  change (0 / 3) with 0 in M. lia.
Qed.

Section CF.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Hypothesis HLW : PBL <= 4 * ws.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Lemma cfunc_mu : forall s, DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 s -> ds_status s = BUSY_STATE ->
    run_mu_ok run_compress_func s flush
    /\ (snd (run_compress_func s flush) = block_done ->
        mu_beta (fst (run_compress_func s flush)) = 0 /\ cs_avail_in (ds_strm (fst (run_compress_func s flush))) = 0).
  Proof using HPBL HLW Hflush.
    intros s Z SB. pose proof Z as (D & P0 & PO0).
    pose proof (DeflInvCore.co_cfg _ _ _ _ _ _ _ D) as C. pose proof (cf_level _ C) as LV.
    assert (LB : ds_lit_bufsize s <= ds_w_size s).
    { pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D) as E1. pose proof (DeflInvCore.co_ws _ _ _ _ _ _ _ D) as E2.
      clear -E1 E2 HLW. lia. }
    destruct (Z.eq_dec (ds_level s) 0) as [L0|L0].
    { pose proof (DeflInvCore.dcore_dsr0 ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      pose proof (rcf_stored s flush L0) as E. unfold run_mu_ok. rewrite E.
      pose proof (DeflMuHrs.stored_mu ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LB) as M. unfold run_mu_ok in M.
      split; [exact M | exact (DeflMuHrs.stored_done ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LB)]. }
    pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
    destruct (Z.eq_dec (ds_strategy s) Z_HUFFMAN_ONLY) as [SG2|SG2].
    { pose proof (rcf_huff s flush L0 SG2) as E. unfold run_mu_ok. rewrite E.
      pose proof (DeflMuHrs.huff_mu ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR SG2 LB) as M. unfold run_mu_ok in M.
      pose proof (DeflMuHrs.huff_done ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR SG2 LB) as HD.
      destruct (DeflInvHuff.huff_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR SG2) as [_ BP].
      split; [exact M|]. intros BD. specialize (HD BD). split; [exact HD|].
      revert M HD BD BP. destruct (deflate_huff s flush) as [s1 bs]. cbn [fst snd]. intros _ HD BD BP. subst bs.
      destruct BP as (P & _ & _ & R). destruct R as (_ & SN & L & _ & MA & _).
      exact (mu_beta_ai0 s1 HD L MA SN (dp_lz _ _ _ _ _ _ _ _ _ _ P)). }
    destruct (Z.eq_dec (ds_strategy s) Z_RLE) as [SG3|SG3].
    { pose proof (rcf_rle s flush L0 SG2 SG3) as E. unfold run_mu_ok. rewrite E.
      pose proof (DeflMuHrs.rle_mu ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR SG3 LB) as M. unfold run_mu_ok in M.
      pose proof (DeflMuHrs.rle_done ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR SG3 LB) as HD.
      destruct (DeflInvRle.rle_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR SG3) as [_ BP].
      split; [exact M|]. intros BD. specialize (HD BD). split; [exact HD|].
      revert M HD BD BP. destruct (deflate_rle s flush) as [s1 bs]. cbn [fst snd]. intros _ HD BD BP. subst bs.
      destruct BP as (P & _ & _ & R). destruct R as (_ & SN & L & _ & MA & _).
      exact (mu_beta_ai0 s1 HD L MA SN (dp_lz _ _ _ _ _ _ _ _ _ _ P)). }
    assert (LZS : lz_strat s) by (split; assumption).
    destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
    { pose proof (rcf_fast s flush L0 LZS L3) as E. unfold run_mu_ok. rewrite E.
      assert (LR : 1 <= ds_level s <= 3) by (clear -LV L0 L3; lia).
      pose proof (DeflMuLz.fast_mu ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LR LZS LB) as M. unfold run_mu_ok in M.
      pose proof (DeflMuLz.fast_done ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LR LZS LB) as HD.
      destruct (DeflInvFast.fast_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR LR LZS) as [_ BP].
      split; [exact M|]. intros BD. specialize (HD BD). split; [exact HD|].
      revert M HD BD BP. destruct (deflate_fast s flush) as [s1 bs]. cbn [fst snd]. intros _ HD BD BP. subst bs.
      destruct BP as (P & _ & _ & R). destruct R as (_ & SN & L & _ & MA & _).
      exact (mu_beta_ai0 s1 HD L MA SN (dp_lz _ _ _ _ _ _ _ _ _ _ P)). }
    { pose proof (rcf_slow s flush L0 LZS L3) as E. unfold run_mu_ok. rewrite E.
      assert (LR : 4 <= ds_level s) by (clear -L3; lia).
      pose proof (DeflMuLz.slow_mu ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LR LZS LB) as M. unfold run_mu_ok in M.
      pose proof (DeflMuLz.slow_done ws hs PBL ILEN OCAP tot0 HPBL flush s Hflush DR LR LZS LB) as HD.
      destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR LR LZS) as [_ BP].
      split; [exact M|]. intros BD. specialize (HD BD). split; [exact HD|].
      revert M HD BD BP. destruct (deflate_slow s flush) as [s1 bs]. cbn [fst snd]. intros _ HD BD BP. subst bs.
      destruct BP as (P & _ & _ & R). destruct R as (_ & SN & L & _ & MA & _).
      exact (mu_beta_ai0 s1 HD L MA SN (dp_lz _ _ _ _ _ _ _ _ _ _ P)). }
  Qed.
End CF.
