(*         (Part D, FG arm transfers,           item 2): the fast arm's SAFE reads no gzhead:
   fast_safe6u FBSAFE (set_gzhead ds g) f <-> fast_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method; the fill, the hash insert, the flush, strip_inv / lm_ok6 / fw_wf and the tail state are
   deflate_slow's (ZdGzkSlowU). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA DeflFast6u_M DeflFast6u_S.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU ZdGzkHuffU.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.
  #[local] Hint Rewrite @ZdGzkSlowU.gz_fstP @ZdGzkSlowU.gz_sndP : gzsl.
  #[local] Hint Rewrite ZdGzkSlowU.gz_st_fill ZdGzkSlowU.gz_st_hash ZdGzkSlowU.gz_st_bflush ZdGzkSlowU.gz_tail_st : gzsw.

  (** *** readers *)
  Lemma gz_fdist : forall X, DeflFast6u_M.fdist (set_gzhead X g) = DeflFast6u_M.fdist X.
  Proof. intros X. unfold DeflFast6u_M.fdist. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fdist_D : forall X, DeflFast6u_M.fdist_D (set_gzhead X g) = DeflFast6u_M.fdist_D X.
  Proof. intros X. unfold DeflFast6u_M.fdist_D. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_ins_cond : forall T, DeflFast6u_M.ins_cond (set_gzhead T g) = DeflFast6u_M.ins_cond T.
  Proof. intros T. unfold DeflFast6u_M.ins_cond. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fl_cond : forall s hh, DeflFast6u_M.fl_cond (set_gzhead s g) hh = DeflFast6u_M.fl_cond s hh.
  Proof. intros s hh. unfold DeflFast6u_M.fl_cond. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_fdist gz_fdist_D gz_ins_cond gz_fl_cond : gzsw.

  (** *** state functions *)
  Lemma gz_fdist_st : forall X, DeflFast6u_M.fdist_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.fdist_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_fml0_st : forall T, DeflFast6u_M.fml0_st (set_gzhead T g) = set_gzhead (DeflFast6u_M.fml0_st T) g.
  Proof. intros T. destruct T; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_fins_st : forall T, DeflFast6u_M.fins_st (set_gzhead T g) = set_gzhead (DeflFast6u_M.fins_st T) g.
  Proof. intros T. unfold DeflFast6u_M.fins_st. gzsolve3 g. Qed.
  Lemma gz_flit_st : forall X, DeflFast6u_M.flit_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.flit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  #[local] Hint Rewrite gz_fdist_st gz_fml0_st gz_fins_st gz_flit_st : gzsw.
  Lemma gz_fmatch_st : forall X, DeflFast6u_M.fmatch_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.fmatch_st X) g.
  Proof.
    intros X. unfold DeflFast6u_M.fmatch_st. rewrite gz_fdist_st, gz_ins_cond.
    destruct (DeflFast6u_M.ins_cond (DeflFast6u_M.fdist_st X)); [apply gz_fins_st | apply gz_fml0_st].
  Qed.
  #[local] Hint Rewrite gz_fmatch_st : gzsw.
  Lemma gz_fdisp : forall X, DeflFast6u_M.fdisp (set_gzhead X g) = gzP g (DeflFast6u_M.fdisp X).
  Proof.
    intros X. unfold DeflFast6u_M.fdisp. rewrite gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (3 <=? ds_match_length X); cbv beta iota; [rewrite gz_fmatch_st | rewrite gz_flit_st];
      rewrite gzsw_gzP_pair; reflexivity.
  Qed.
  Lemma gz_st_lmf : forall s hh, DeflFast6u_M.st_lmf (set_gzhead s g) hh = set_gzhead (DeflFast6u_M.st_lmf s hh) g.
  Proof. intros s hh. unfold DeflFast6u_M.st_lmf. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_fdisp gz_st_lmf : gzsw.
  Lemma gz_f_rest : forall s, DeflFast6u_M.f_rest (set_gzhead s g) = gzP g (DeflFast6u_M.f_rest s).
  Proof.
    intros s. unfold DeflFast6u_M.f_rest. cbv zeta. rewrite ZdGzkSlowU.gz_st_hash. autorewrite with gzsl.
    rewrite gz_st_lmf, gz_fdisp. autorewrite with gzsl. apply ZdGzkSlowU.gz_st_bflush.
  Qed.
  Lemma gz_f_body : forall s flush, DeflFast6u_M.f_body (set_gzhead s g) flush = gzP g (DeflFast6u_M.f_body s flush).
  Proof.
    intros s flush. unfold DeflFast6u_M.f_body. rewrite ZdGzkSlowU.gz_st_fill.
    destruct (st_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_f_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. exact (ZdGzkSlowU.gz_flush_ok6 g FBSAFE FBgz). Qed.

  (* each callee's result is generalized before the rewrite base runs (           item 4) *)
  Lemma gz_fdisp_ok : forall ws X,
    DeflFast6u_S.fdisp_ok FBSAFE ws (set_gzhead X g) <-> DeflFast6u_S.fdisp_ok FBSAFE ws X.
  Proof.
    intros ws X. unfold DeflFast6u_S.fdisp_ok. rewrite ZdGzkSlowU.gz_strip_inv, gz_fdisp. autorewrite with gzsl.
    rewrite gz_flush_ok6. generalize (DeflFast6u_M.fdisp X); intros p. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_fhash_ok : forall ws s1,
    DeflFast6u_S.fhash_ok FBSAFE ws (set_gzhead s1 g) <-> DeflFast6u_S.fhash_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold DeflFast6u_S.fhash_ok. rewrite ZdGzkSlowU.gz_strip_inv, ZdGzkSlowU.gz_st_hash.
    autorewrite with gzsl. rewrite gz_fl_cond, ZdGzkSlowU.gz_lm_ok6, gz_st_lmf, gz_fdisp_ok.
    destruct (st_hash s1) as [s2 hh]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_fstep_ok : forall ws hs s flush,
    DeflFast6u_S.fstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflFast6u_S.fstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold DeflFast6u_S.fstep_ok. rewrite ZdGzkSlowU.gz_st_fill. autorewrite with gzsl.
    rewrite ZdGzkSlowU.gz_fw_wf, ZdGzkHuffU.gz_BSI, gz_fhash_ok.
    destruct (st_fill s flush) as [s1 o]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_floop_ok : forall ws hs fuel s flush,
    DeflFast6u_S.floop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> DeflFast6u_S.floop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflFast6u_S.floop_ok_S, gz_fstep_ok, gz_f_body. autorewrite with gzsl.
    destruct (DeflFast6u_M.f_body s flush) as [s1 o]. cbn [fst snd].
    destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_ftail_ok : forall s flush,
    DeflFast6u_S.ftail_ok FBSAFE (set_gzhead s g) flush <-> DeflFast6u_S.ftail_ok FBSAFE s flush.
  Proof.
    intros s flush. unfold DeflFast6u_S.ftail_ok. rewrite ZdGzkSlowU.gz_tail_st, !gz_flush_ok6.
    autorewrite with gzsw. reflexivity.
  Qed.

  (** *** the arm *)
  Theorem fast_safe6u_gz : forall ds f,
    DeflFast6u_S.fast_safe6u FBSAFE (set_gzhead ds g) f <-> DeflFast6u_S.fast_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflFast6u_S.fast_safe6u.
    rewrite gzsw_lz_fuel, gzsw_ds_w_size, gzsw_ds_hash_size, gz_floop_ok, gzsw_deflate_fast_loop.
    autorewrite with gzsl.
    destruct (deflate_fast_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite gz_ftail_ok. reflexivity.
  Qed.
End Gz.
