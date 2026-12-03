(*              (Part D, FG P,          ): the P rle arm's SAFE reads no gzhead:
   rle_safe6p FBSAFE (set_gzhead ds g) f <-> rle_safe6p FBSAFE ds f, given the same for FBSAFE (FB6's transfer, a premise
   as in ZdGzkSlowP). As ZdGzkHuffP: the readers and the let-chain step functions of D6P/DeflRle6p_M go by the record
   (`destruct; reflexivity`), the fill by gzsolve3, the Prop readers by targeted gzsw rewrites with every callee result
   generalized first, the loop rloop_ok by induction on the fuel; the tail is deflate_huff's (ZdGzkHuffP.gz_htail_ok).
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_Mp DeflHuff6p_M DeflRle6p_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdGzkSlowP ZdGzkHuffP.
Import ListNotations.
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  Lemma gz_fstR : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndR : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.

  (** *** readers and step functions, by the record *)
  Lemma gz_r_scan_st : forall X, r_scan_st (set_gzhead X g) = set_gzhead (r_scan_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_rlit_st : forall X, rlit_st (set_gzhead X g) = set_gzhead (rlit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_rdist_st : forall X, rdist_st (set_gzhead X g) = set_gzhead (rdist_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.

  (** *** the body *)
  Lemma gz_r_fill : forall s flush, r_fill (set_gzhead s g) flush = gzP g (r_fill s flush).
  Proof. intros s flush. unfold r_fill. gzsolve3 g. Qed.
  Lemma gz_r_bf : forall s b, r_bf (set_gzhead s g) b = gzP g (r_bf s b).
  Proof.
    intros s [|]; unfold r_bf; [| reflexivity].
    rewrite gzsw_flush_block. generalize (flush_block s 0). intros [X [bs|]]; reflexivity.
  Qed.
  Lemma gz_r_rest : forall s1, r_rest (set_gzhead s1 g) = gzP g (r_rest s1).
  Proof.
    intros s1. unfold r_rest. cbv zeta. rewrite gz_r_scan_st. generalize (r_scan_st s1). intros s2.
    rewrite gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (MIN_MATCH <=? ds_match_length s2); [rewrite gz_rdist_st | rewrite gz_rlit_st]; apply gz_r_bf.
  Qed.
  Lemma gz_r_body : forall s flush, r_body (set_gzhead s g) flush = gzP g (r_body s flush).
  Proof.
    intros s flush. unfold r_body. rewrite gz_r_fill.
    destruct (r_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_r_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_rrest_ok : forall ws s1, rrest_ok FBSAFE ws (set_gzhead s1 g) <-> rrest_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold rrest_ok. cbv zeta. rewrite gz_r_scan_st.
    assert (E : forall s2, (ds_sym_next (set_gzhead s2 g) + 3 = ds_sym_end (set_gzhead s2 g) ->
                            flush_ok6p FBSAFE (if MIN_MATCH <=? ds_match_length (set_gzhead s2 g)
                                               then rdist_st (set_gzhead s2 g) else rlit_st (set_gzhead s2 g)) 0)
                           <-> (ds_sym_next s2 + 3 = ds_sym_end s2 ->
                                flush_ok6p FBSAFE (if MIN_MATCH <=? ds_match_length s2 then rdist_st s2 else rlit_st s2) 0)).
    { intros s2. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end, gzsw_ds_match_length.
      destruct (MIN_MATCH <=? ds_match_length s2); [rewrite gz_rdist_st | rewrite gz_rlit_st];
        rewrite (ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz); reflexivity. }
    rewrite (E (r_scan_st s1)). generalize (r_scan_st s1). intros s2.
    rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_sym_next, gzsw_ds_lit_bufsize, gzsw_ds_sym_end, gzsw_ds_window,
      gzsw_ds_dyn_ltree_fc, gzsw_ds_dyn_dtree_fc.
    reflexivity.
  Qed.
  Lemma gz_rstep_ok : forall ws hs s flush, rstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> rstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold rstep_ok. rewrite gz_r_fill, gzsw_ds_lookahead, gzsw_ds_wrap, (ZdGzkSlowP.gz_fw_wf g).
    generalize (r_fill s flush). intros [s1 o]. rewrite gz_fstR, gz_sndR. cbn [fst snd].
    rewrite gzsw_ds_lookahead, gzsw_ds_strstart, gz_rrest_ok. reflexivity.
  Qed.
  Lemma gz_rloop_ok : forall ws hs fuel s flush,
    rloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> rloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !rloop_ok_S, gz_rstep_ok, gz_r_body. generalize (r_body s flush). intros [s1 o].
    rewrite gz_fstR, gz_sndR. cbn [fst snd]. destruct o; try rewrite IH; reflexivity.
  Qed.

  (** *** the arm *)
  Theorem rle_safe6p_gz : forall ds f, rle_safe6p FBSAFE (set_gzhead ds g) f <-> rle_safe6p FBSAFE ds f.
  Proof.
    intros ds f. unfold rle_safe6p.
    rewrite gzsw_ds_w_size, gzsw_ds_hash_size, gzsw_lz_fuel, gzsw_deflate_rle_loop, gz_rloop_ok.
    generalize (deflate_rle_loop (lz_fuel ds) ds f). intros [X o]. rewrite gz_fstR, gz_sndR. cbn [fst snd].
    destruct o as [o|]; [reflexivity|]. rewrite (ZdGzkHuffP.gz_htail_ok g FBSAFE FBgz). reflexivity.
  Qed.
End Gz.
