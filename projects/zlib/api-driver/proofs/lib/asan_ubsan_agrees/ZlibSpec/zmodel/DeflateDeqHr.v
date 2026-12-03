(*           (          , piece (c) of S6.4 part 2,          ): run_compress_func's DEQ for EVERY strategy.
   DeflateDeqCore.cfunc_rel carries HWL = HWI /\ (level <> 0 -> lz_strat), so it covers level 0 and the lz strategies.
   cfunc_rel_any takes HWI only: those cases go through cfunc_rel, and HUFFMAN_ONLY / RLE at level <> 0 go through
   the twins DeflateDeqHuff.deflate_huff_rel / DeflateDeqRle.deflate_rle_rel. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv DeflInvFbo DeflInvCore DeflInvSlow2
  DeflateDeq DeflateDeqLz DeflateDeqLz2 DeflateDeqSlow DeflateDeqCore DeflateDeqHuff DeflateDeqRle.
Local Open Scope Z_scope.

Section CF.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush < 16.
  Hypothesis X1' : smatch_mid_stmt.
  Hypothesis X2' : slit_mid_stmt.
  Hypothesis X3' : stail_mid_stmt.

  Lemma cfunc_rel_any : forall s1 s2, DREL s1 s2 -> HWI s1 -> ZB ws hs PBL ILEN OCAP tot0 s1 ->
    ds_status s1 = BUSY_STATE -> flush <= 5 ->
    snd (run_compress_func s2 flush) = snd (run_compress_func s1 flush)
    /\ DREL (fst (run_compress_func s1 flush)) (fst (run_compress_func s2 flush))
    /\ HWI (fst (run_compress_func s1 flush)).
  Proof.
    intros s1 s2 DR HW Z1 Hst Hf5.
    assert (VIA : HWL s1 -> snd (run_compress_func s2 flush) = snd (run_compress_func s1 flush)
                  /\ DREL (fst (run_compress_func s1 flush)) (fst (run_compress_func s2 flush))
                  /\ HWI (fst (run_compress_func s1 flush))).
    { intros HL. destruct (cfunc_rel ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush X1' X2' X3' s1 s2 DR HL Z1 Hst Hf5)
        as (Eb & DR1 & [HW1 _]). split; [exact Eb|]. split; [exact DR1 | exact HW1]. }
    destruct (Z.eq_dec (ds_level s1) 0) as [L0|L0].
    { apply VIA. split; [exact HW | intros H; exfalso; exact (H L0)]. }
    destruct Z1 as (DC & P0 & PO0).
    pose proof (dcore_drun ws hs PBL ILEN OCAP tot0 s1 DC P0 PO0 Hst L0) as D.
    pose proof (DRELh_eq _ _ _ DR) as (_ & _ & _ & _ & Ev & _ & _ & _ & _ & _ & Est & _).
    destruct (Z.eq_dec (ds_strategy s1) Z_HUFFMAN_ONLY) as [SH|SH].
    { unfold run_compress_func. rewrite Ev, Est.
      rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_eq _ _) SH).
      exact (deflate_huff_rel ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s1 s2 DR HW D SH). }
    destruct (Z.eq_dec (ds_strategy s1) Z_RLE) as [SR|SR].
    { unfold run_compress_func. rewrite Ev, Est.
      rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) SH), (proj2 (Z.eqb_eq _ _) SR).
      exact (deflate_rle_rel ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s1 s2 DR HW D SR). }
    apply VIA. split; [exact HW | intros _; split; [exact SH | exact SR]].
  Qed.
End CF.
