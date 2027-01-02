(*              (Part D, FG P,          ): the P fast arm's SAFE reads no gzhead:
   fast_safe6p FBSAFE (set_gzhead ds g) f <-> fast_safe6p FBSAFE ds f, given the same for FBSAFE (FB6's transfer, a
   premise as in ZdGzkSlowP). As ZdGzkHuffP / ZdGzkRleP: the readers and the let-chain step functions of
   D6P/DeflFast6p_M go by the record, the callees with a loop (deflate_fast_insert, longest_match) by their gzsw lemma
   with the result generalized, the Prop readers of D6P/DeflFast6p_S by targeted gzsw rewrites; st_hash / st_fill /
   st_bflush / strip_inv / lm_ok6p / tail_st / flush_ok6p are the slow kit's (ZdGzkSlowP). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_2p DeflSlow6_Mp DeflFast6p_M DeflFast6p_S.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdGzkSlowP.
Import ListNotations.
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  Lemma gz_fstF : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndF : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.

  (** *** readers and step functions *)
  Lemma gz_fdist_D : forall X, fdist_D (set_gzhead X g) = fdist_D X.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_fdist_st : forall X, fdist_st (set_gzhead X g) = set_gzhead (fdist_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_fml0_st : forall X, fml0_st (set_gzhead X g) = set_gzhead (fml0_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_ins_cond : forall X, ins_cond (set_gzhead X g) = ins_cond X.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_flit_st : forall X, flit_st (set_gzhead X g) = set_gzhead (flit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_fl_cond : forall s hh, fl_cond (set_gzhead s g) hh = fl_cond s hh.
  Proof. intros s hh. destruct s; reflexivity. Qed.

  Lemma gz_fins_st : forall X, fins_st (set_gzhead X g) = set_gzhead (fins_st X) g.
  Proof.
    intros X. unfold fins_st. cbv zeta. rewrite gzsw_ds_match_length, gzsw_set_match_length, gzsw_deflate_fast_insert.
    generalize (deflate_fast_insert (Z.to_nat (ds_match_length X - 1)) (set_match_length X (ds_match_length X - 1))).
    intros U. destruct U; reflexivity.
  Qed.
  Lemma gz_fmatch_st : forall X, fmatch_st (set_gzhead X g) = set_gzhead (fmatch_st X) g.
  Proof.
    intros X. unfold fmatch_st. rewrite gz_fdist_st, gz_ins_cond.
    destruct (ins_cond (fdist_st X)); [apply gz_fins_st | apply gz_fml0_st].
  Qed.
  Lemma gz_fdisp : forall X, fdisp (set_gzhead X g) = gzP g (fdisp X).
  Proof.
    intros X. unfold fdisp. rewrite gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    (* gzP unfolded before the closing reflexivity: against the folded gzP the conversion unfolded fmatch_st and did not
       end in 3 min *)
    destruct (3 <=? ds_match_length X); [rewrite gz_fmatch_st | rewrite gz_flit_st]; unfold gzP; cbn [fst snd];
      reflexivity.
  Qed.
  Lemma gz_st_lmf : forall s hh, st_lmf (set_gzhead s g) hh = set_gzhead (st_lmf s hh) g.
  Proof.
    intros s hh. unfold st_lmf. rewrite gz_fl_cond. destruct (fl_cond s hh); [| reflexivity].
    rewrite gzsw_longest_match. generalize (longest_match s hh). intros [X v]. destruct X; reflexivity.
  Qed.

  (** *** the body *)
  Lemma gz_f_rest : forall s1, f_rest (set_gzhead s1 g) = gzP g (f_rest s1).
  Proof.
    intros s1. unfold f_rest. cbv zeta. rewrite (ZdGzkSlowP.gz_st_hash g). generalize (st_hash s1). intros [s2 hh].
    rewrite gz_fstF, gz_sndF. cbn [fst snd]. rewrite gz_st_lmf. generalize (st_lmf s2 hh). intros X.
    rewrite gz_fdisp. generalize (fdisp X). intros [Y b]. rewrite gz_fstF, gz_sndF. cbn [fst snd].
    apply (ZdGzkSlowP.gz_st_bflush g).
  Qed.
  Lemma gz_f_body : forall s flush, f_body (set_gzhead s g) flush = gzP g (f_body s flush).
  Proof.
    intros s flush. unfold f_body. rewrite (ZdGzkSlowP.gz_st_fill g).
    destruct (st_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_f_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_fdisp_ok : forall ws X, fdisp_ok FBSAFE ws (set_gzhead X g) <-> fdisp_ok FBSAFE ws X.
  Proof.
    intros ws X. unfold fdisp_ok. rewrite gz_fdisp, gz_fstF, (ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz),
      (ZdGzkSlowP.gz_strip_inv g), gz_fdist_D.
    generalize (flush_ok6p FBSAFE (fst (fdisp X)) 0). intros FO.
    rewrite gzsw_ds_lookahead, gzsw_ds_strstart, gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    reflexivity.
  Qed.
  Lemma gz_fhash_ok : forall ws s1, fhash_ok FBSAFE ws (set_gzhead s1 g) <-> fhash_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold fhash_ok. rewrite (ZdGzkSlowP.gz_strip_inv g), gzsw_ds_lookahead, gzsw_ds_strstart,
      (ZdGzkSlowP.gz_st_hash g).
    generalize (st_hash s1). intros [s2 hh]. rewrite gz_fstF, gz_sndF. cbn [fst snd].
    rewrite gz_fl_cond, (ZdGzkSlowP.gz_lm_ok6 g), gz_st_lmf, gz_fdisp_ok. reflexivity.
  Qed.
  Lemma gz_fstep_ok : forall ws hs s flush, fstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> fstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold fstep_ok. rewrite (ZdGzkSlowP.gz_st_fill g), gzsw_ds_lookahead, gzsw_ds_wrap,
      (ZdGzkSlowP.gz_fw_wf g).
    generalize (st_fill s flush). intros [s1 o]. rewrite gz_fstF, gz_sndF. cbn [fst snd].
    rewrite gzsw_ds_lookahead, gz_fhash_ok. reflexivity.
  Qed.
  Lemma gz_floop_ok : forall ws hs fuel s flush,
    floop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> floop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !floop_ok_S, gz_fstep_ok, gz_f_body. generalize (f_body s flush). intros [s1 o].
    rewrite gz_fstF, gz_sndF. cbn [fst snd]. destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_ftail_ok : forall s flush, ftail_ok FBSAFE (set_gzhead s g) flush <-> ftail_ok FBSAFE s flush.
  Proof.
    intros s flush. unfold ftail_ok. rewrite (ZdGzkSlowP.gz_tail_st g), !(ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz).
    rewrite gzsw_ds_strstart, gzsw_ds_block_start, gzsw_ds_sym_next. reflexivity.
  Qed.

  (** *** the arm *)
  Theorem fast_safe6p_gz : forall ds f, fast_safe6p FBSAFE (set_gzhead ds g) f <-> fast_safe6p FBSAFE ds f.
  Proof.
    intros ds f. unfold fast_safe6p.
    rewrite gzsw_ds_w_size, gzsw_ds_hash_size, gzsw_lz_fuel, gzsw_deflate_fast_loop, gz_floop_ok.
    generalize (deflate_fast_loop (lz_fuel ds) ds f). intros [X o]. rewrite gz_fstF, gz_sndF. cbn [fst snd].
    destruct o as [o|]; [reflexivity|]. rewrite gz_ftail_ok. reflexivity.
  Qed.
End Gz.
