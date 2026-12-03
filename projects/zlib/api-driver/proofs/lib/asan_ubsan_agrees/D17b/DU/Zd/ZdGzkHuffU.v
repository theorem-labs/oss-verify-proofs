(*         (Part D, FG arm transfers,           item 2): the huff arm's SAFE reads no gzhead:
   huff_safe6u FBSAFE (set_gzhead ds g) f <-> huff_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method (ZdGzkSlowU): the state functions commute with set_gzhead (gzsolve3, or by cases on the fill
   for the body), the Prop readers are iffs, the loop by induction on its fuel; each callee's result is generalized and
   each state `if` cased BEFORE the rewrite base runs. flush_ok6 / fw_wf come from ZdGzkSlowU. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.
  #[local] Hint Rewrite @ZdGzkSlowU.gz_fstP @ZdGzkSlowU.gz_sndP : gzsl.

  (** *** state functions *)
  Lemma gz_hlit0 : forall X, DeflHuff6u_M.hlit0 (set_gzhead X g) = set_gzhead (DeflHuff6u_M.hlit0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  #[local] Hint Rewrite gz_hlit0 : gzsw.
  Lemma gz_hlit_st : forall X, DeflHuff6u_M.hlit_st (set_gzhead X g) = set_gzhead (DeflHuff6u_M.hlit_st X) g.
  Proof. intros X. unfold DeflHuff6u_M.hlit_st. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_hlit_st : gzsw.
  Lemma gz_h_fill : forall s flush, DeflHuff6u_M.h_fill (set_gzhead s g) flush = gzP g (DeflHuff6u_M.h_fill s flush).
  Proof. intros s flush. unfold DeflHuff6u_M.h_fill. gzsolve3 g. Qed.
  (* by hand: gzsolve3 took over 15 s here (flush_block over hlit_st) *)
  Lemma gz_h_lit : forall s, DeflHuff6u_M.h_lit (set_gzhead s g) = gzP g (DeflHuff6u_M.h_lit s).
  Proof.
    intros s. unfold DeflHuff6u_M.h_lit. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end, gz_hlit_st, gzsw_flush_block.
    destruct (ds_sym_next s + 3 =? ds_sym_end s); [| reflexivity].
    autorewrite with gzsl. generalize (flush_block (DeflHuff6u_M.hlit_st s) 0); intros [s1 [bs|]]; reflexivity.
  Qed.
  Lemma gz_h_body : forall s flush, DeflHuff6u_M.h_body (set_gzhead s g) flush = gzP g (DeflHuff6u_M.h_body s flush).
  Proof.
    intros s flush. unfold DeflHuff6u_M.h_body. rewrite gz_h_fill.
    destruct (DeflHuff6u_M.h_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_h_lit. reflexivity.
  Qed.

  Lemma gz_BSI : forall s, FillWin6uA.BSI (set_gzhead s g) <-> FillWin6uA.BSI s.
  Proof. intros s. unfold FillWin6uA.BSI. autorewrite with gzsw. reflexivity. Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. exact (ZdGzkSlowU.gz_flush_ok6 g FBSAFE FBgz). Qed.

  Lemma gz_hlit_ok : forall ws s,
    DeflHuff6u_M.hlit_ok FBSAFE ws (set_gzhead s g) <-> DeflHuff6u_M.hlit_ok FBSAFE ws s.
  Proof.
    intros ws s. unfold DeflHuff6u_M.hlit_ok. rewrite gz_hlit_st, gz_flush_ok6.
    generalize (DeflHuff6u_M.hlit_st s); intros Y. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_hstep_ok : forall ws hs s flush,
    DeflHuff6u_M.hstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflHuff6u_M.hstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold DeflHuff6u_M.hstep_ok. rewrite gz_h_fill. autorewrite with gzsl.
    rewrite ZdGzkSlowU.gz_fw_wf, gz_BSI, gz_hlit_ok.
    destruct (DeflHuff6u_M.h_fill s flush) as [s1 o]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_hloop_ok : forall ws hs fuel s flush,
    DeflHuff6u_M.hloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> DeflHuff6u_M.hloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflHuff6u_M.hloop_ok_S, gz_hstep_ok, gz_h_body. autorewrite with gzsl.
    destruct (DeflHuff6u_M.h_body s flush) as [s1 o]. cbn [fst snd].
    destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_htail_ok : forall s flush,
    DeflHuff6u_M.htail_ok FBSAFE (set_gzhead s g) flush <-> DeflHuff6u_M.htail_ok FBSAFE s flush.
  Proof.
    intros s flush. unfold DeflHuff6u_M.htail_ok. cbv zeta. rewrite gzsw_set_insert, !gz_flush_ok6.
    generalize (set_insert s 0); intros X. autorewrite with gzsw. reflexivity.
  Qed.

  (** *** the arm *)
  Theorem huff_safe6u_gz : forall ds f,
    DeflHuff6u_M.huff_safe6u FBSAFE (set_gzhead ds g) f <-> DeflHuff6u_M.huff_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflHuff6u_M.huff_safe6u.
    rewrite gzsw_lz_fuel, gzsw_ds_w_size, gzsw_ds_hash_size, gz_hloop_ok, gzsw_deflate_huff_loop.
    autorewrite with gzsl.
    destruct (deflate_huff_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite gz_htail_ok. reflexivity.
  Qed.
End Gz.
