(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_Mp DeflHuff6p_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdGzkSlowP.
Import ListNotations.
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  Lemma gz_fstH : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndH : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.
  #[local] Hint Rewrite @gz_fstH @gz_sndH : gzsl.

  

  Lemma gz_hlit0 : forall X, hlit0 (set_gzhead X g) = set_gzhead (hlit0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  #[local] Hint Rewrite gz_hlit0 : gzsw.
  Lemma gz_hlit_st : forall X, hlit_st (set_gzhead X g) = set_gzhead (hlit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  #[local] Hint Rewrite gz_hlit_st : gzsw.
  Lemma gz_h_fill : forall s flush, h_fill (set_gzhead s g) flush = gzP g (h_fill s flush).
  Proof. intros s flush. unfold h_fill. gzsolve3 g. Qed.
  Lemma gz_h_lit : forall s, h_lit (set_gzhead s g) = gzP g (h_lit s).
  Proof.
    intros s. unfold h_lit. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (ds_sym_next s + 3 =? ds_sym_end s); [| rewrite gz_hlit_st; reflexivity].
    rewrite gz_hlit_st, gzsw_flush_block. generalize (flush_block (hlit_st s) 0). intros [X [bs|]]; reflexivity.
  Qed.
  #[local] Hint Rewrite gz_h_fill gz_h_lit : gzsw.
  Lemma gz_h_body : forall s flush, h_body (set_gzhead s g) flush = gzP g (h_body s flush).
  Proof.
    intros s flush. unfold h_body. rewrite gz_h_fill.
    destruct (h_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_h_lit. reflexivity.
  Qed.
  #[local] Hint Rewrite gz_h_body : gzsw.

   
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  

  Lemma gz_hlit_ok : forall ws s, hlit_ok FBSAFE ws (set_gzhead s g) <-> hlit_ok FBSAFE ws s.
  Proof.
    intros ws s. unfold hlit_ok. rewrite gz_hlit_st, (ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz).
    generalize (flush_ok6p FBSAFE (hlit_st s) 0). intros FO.
    rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_sym_next, gzsw_ds_lit_bufsize, gzsw_ds_sym_end, gzsw_ds_window,
      gzsw_ds_dyn_ltree_fc.
    reflexivity.
  Qed.
  Lemma gz_hstep_ok : forall ws hs s flush, hstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> hstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold hstep_ok. rewrite gz_h_fill, gzsw_ds_lookahead, gzsw_ds_wrap, (ZdGzkSlowP.gz_fw_wf g).
    generalize (h_fill s flush). intros [s1 o]. rewrite gz_fstH, gz_sndH. cbn [fst snd].
    rewrite gzsw_ds_lookahead, gz_hlit_ok. reflexivity.
  Qed.
  Lemma gz_hloop_ok : forall ws hs fuel s flush,
    hloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> hloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !hloop_ok_S, gz_hstep_ok, gz_h_body. generalize (h_body s flush). intros [s1 o].
    rewrite gz_fstH, gz_sndH. cbn [fst snd]. destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_htail_ok : forall s flush, htail_ok FBSAFE (set_gzhead s g) flush <-> htail_ok FBSAFE s flush.
  Proof.
    intros s flush. unfold htail_ok. cbv zeta. rewrite gzsw_set_insert, !(ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz).
    generalize (set_insert s 0). intros X.
    rewrite gzsw_ds_strstart, gzsw_ds_block_start, gzsw_ds_sym_next. reflexivity.
  Qed.

   
  Theorem huff_safe6p_gz : forall ds f, huff_safe6p FBSAFE (set_gzhead ds g) f <-> huff_safe6p FBSAFE ds f.
  Proof.
    intros ds f. unfold huff_safe6p.
    rewrite gzsw_ds_w_size, gzsw_ds_hash_size, gzsw_lz_fuel, gzsw_deflate_huff_loop, gz_hloop_ok.
    generalize (deflate_huff_loop (lz_fuel ds) ds f). intros [X o]. rewrite gz_fstH, gz_sndH. cbn [fst snd].
    destruct o as [o|]; [reflexivity|]. rewrite gz_htail_ok. reflexivity.
  Qed.
End Gz.
