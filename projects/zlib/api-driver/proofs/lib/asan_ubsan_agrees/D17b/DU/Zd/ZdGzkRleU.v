(*         (Part D, FG arm transfers,           item 2): the rle arm's SAFE reads no gzhead:
   rle_safe6u FBSAFE (set_gzhead ds g) f <-> rle_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method (ZdGzkSlowU / ZdGzkHuffU); the tail is deflate_huff's (ZdGzkHuffU.gz_htail_ok). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA DeflHuff6u_M DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU ZdGzkHuffU.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.
  #[local] Hint Rewrite @ZdGzkSlowU.gz_fstP @ZdGzkSlowU.gz_sndP : gzsl.

  (** *** readers: the scan *)
  Lemma gz_r_ok3 : forall s, DeflRle6u_M.r_ok3 (set_gzhead s g) = DeflRle6u_M.r_ok3 s.
  Proof. intros s. unfold DeflRle6u_M.r_ok3. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_r_scanv : forall s, DeflRle6u_M.r_scanv (set_gzhead s g) = DeflRle6u_M.r_scanv s.
  Proof. intros s. unfold DeflRle6u_M.r_scanv. cbv zeta. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_r_ok3 gz_r_scanv : gzsw.
  Lemma gz_r_ml : forall s, DeflRle6u_M.r_ml (set_gzhead s g) = DeflRle6u_M.r_ml s.
  Proof. intros s. unfold DeflRle6u_M.r_ml. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_r_ml : gzsw.

  (** *** state functions *)
  Lemma gz_r_scan_st : forall s, DeflRle6u_M.r_scan_st (set_gzhead s g) = set_gzhead (DeflRle6u_M.r_scan_st s) g.
  Proof. intros s. unfold DeflRle6u_M.r_scan_st. gzsolve3 g. Qed.
  Lemma gz_rlit0 : forall X, DeflRle6u_M.rlit0 (set_gzhead X g) = set_gzhead (DeflRle6u_M.rlit0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_rdist0 : forall X, DeflRle6u_M.rdist0 (set_gzhead X g) = set_gzhead (DeflRle6u_M.rdist0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  #[local] Hint Rewrite gz_r_scan_st gz_rlit0 gz_rdist0 : gzsw.
  Lemma gz_rlit_st : forall X, DeflRle6u_M.rlit_st (set_gzhead X g) = set_gzhead (DeflRle6u_M.rlit_st X) g.
  Proof. intros X. unfold DeflRle6u_M.rlit_st. gzsolve3 g. Qed.
  Lemma gz_rdist_st : forall X, DeflRle6u_M.rdist_st (set_gzhead X g) = set_gzhead (DeflRle6u_M.rdist_st X) g.
  Proof. intros X. unfold DeflRle6u_M.rdist_st. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_rlit_st gz_rdist_st : gzsw.
  Lemma gz_r_fill : forall s flush, DeflRle6u_M.r_fill (set_gzhead s g) flush = gzP g (DeflRle6u_M.r_fill s flush).
  Proof. intros s flush. unfold DeflRle6u_M.r_fill. gzsolve3 g. Qed.
  Lemma gz_r_bf : forall s b, DeflRle6u_M.r_bf (set_gzhead s g) b = gzP g (DeflRle6u_M.r_bf s b).
  Proof. intros s b. unfold DeflRle6u_M.r_bf. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_r_bf : gzsw.
  (* by hand: gzsolve3 took over 20 s here (r_bf over rdist_st / rlit_st of the scan's state) *)
  Lemma gz_r_rest : forall s, DeflRle6u_M.r_rest (set_gzhead s g) = gzP g (DeflRle6u_M.r_rest s).
  Proof.
    intros s. unfold DeflRle6u_M.r_rest. cbv zeta.
    rewrite gz_r_scan_st, gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (MIN_MATCH <=? ds_match_length (DeflRle6u_M.r_scan_st s)); rewrite ?gz_rdist_st, ?gz_rlit_st, gz_r_bf;
      reflexivity.
  Qed.
  Lemma gz_r_body : forall s flush, DeflRle6u_M.r_body (set_gzhead s g) flush = gzP g (DeflRle6u_M.r_body s flush).
  Proof.
    intros s flush. unfold DeflRle6u_M.r_body. rewrite gz_r_fill.
    destruct (DeflRle6u_M.r_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_r_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. exact (ZdGzkSlowU.gz_flush_ok6 g FBSAFE FBgz). Qed.

  (* the state `if` is cased and the scan's state generalized before the rewrite base (           item 4) *)
  Lemma gz_rrest_ok : forall ws s1,
    DeflRle6u_M.rrest_ok FBSAFE ws (set_gzhead s1 g) <-> DeflRle6u_M.rrest_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold DeflRle6u_M.rrest_ok. cbv zeta. rewrite gz_r_scan_st, gzsw_ds_match_length.
    destruct (MIN_MATCH <=? ds_match_length (DeflRle6u_M.r_scan_st s1)); cbv beta iota;
      [rewrite gz_rdist_st, gz_flush_ok6; generalize (DeflRle6u_M.rdist_st (DeflRle6u_M.r_scan_st s1))
      | rewrite gz_rlit_st, gz_flush_ok6; generalize (DeflRle6u_M.rlit_st (DeflRle6u_M.r_scan_st s1))]; intros Y;
      generalize (DeflRle6u_M.r_scan_st s1); intros X; autorewrite with gzsw; reflexivity.
  Qed.
  Lemma gz_rstep_ok : forall ws hs s flush,
    DeflRle6u_M.rstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflRle6u_M.rstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold DeflRle6u_M.rstep_ok. rewrite gz_r_fill. autorewrite with gzsl.
    rewrite ZdGzkSlowU.gz_fw_wf, ZdGzkHuffU.gz_BSI, gz_rrest_ok.
    destruct (DeflRle6u_M.r_fill s flush) as [s1 o]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_rloop_ok : forall ws hs fuel s flush,
    DeflRle6u_M.rloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> DeflRle6u_M.rloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflRle6u_M.rloop_ok_S, gz_rstep_ok, gz_r_body. autorewrite with gzsl.
    destruct (DeflRle6u_M.r_body s flush) as [s1 o]. cbn [fst snd].
    destruct o; try rewrite IH; reflexivity.
  Qed.

  (** *** the arm *)
  Theorem rle_safe6u_gz : forall ds f,
    DeflRle6u_M.rle_safe6u FBSAFE (set_gzhead ds g) f <-> DeflRle6u_M.rle_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflRle6u_M.rle_safe6u.
    rewrite gzsw_lz_fuel, gzsw_ds_w_size, gzsw_ds_hash_size, gz_rloop_ok, gzsw_deflate_rle_loop.
    autorewrite with gzsl.
    destruct (deflate_rle_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite (ZdGzkHuffU.gz_htail_ok g FBSAFE FBgz). reflexivity.
  Qed.
End Gz.
