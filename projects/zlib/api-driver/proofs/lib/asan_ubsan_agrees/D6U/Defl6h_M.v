(*         (Part D, unit E, E8a / E8b,           ): deflate()'s model stages for every flush value 0..5 (D6U), on top of
            's Defl6g_M (which stays untouched; it covers NO / FULL / FINISH with input):
   - bd_stg f: deflate_blocks' work after block_done, by flush: PARTIAL _tr_align, BLOCK nothing, FULL the stored marker
     block with CLEAR_HASH (D6S's bd_st), any other flush the stored marker block alone (SYNC).
   - live_coreh: Defl6g_M's live_coreg with the block_done branch over bd_stg and the RANK test's Z_BUF_ERROR return
     (pending = 0, no input, RANK(flush) <= RANK(old flush), flush <> FINISH).
   - dliveh / dsafe6h: dliveg / dsafe6g with flush in 0..5 and no `avail_in = 0 -> flush = FINISH` (FINISH_STATE still
     pins flush = FINISH: f1's error stays E7's); the block_done clause by flush.
   - core_liveh: deflate_core = live_coreh under dsafe6h.
           (E16 raw deflate,           ): wrap 0 too, as in Defl6g_M: at status 42 a raw stream skips the header (X4g
   is set_status X3 113 there), the header clauses ask wrap <> 0, the wrap conjuncts are -1 .. 1.
           (E9d,           ): every window size and memLevel, as in Defl6g_M: w_bits 9 .. 15, strstart below 2 ^ 31 at
   status 42 (a preset dictionary), and FULL's block_done clause no longer pins hash_size = w_size = 32768.
           (E14 gzip wrapper,           ): wrap 2 (gzhead == NULL). dliveh's statuses add GZIP_STATE 57 (with wrap 2, no
   pending output and a NULL gzhead; the 42 conjunct carries its clause), the wraps are -2 .. 2. At status 57 deflate()
   writes the gzip header (Defl6g_M.X4zg) and returns early while output is pending (live_coreh's new clause; dsafe6h's
   header conjunct carries its precondition, G4h its "no early return"). The trailer is wrap-aware (trl_stg: the
   8-byte crc32 / total_in trailer tb_post at wrap 2, D6S's trl_st else; live_tailg, X8h); dsafe6h's trailer clause
   asks 8 bytes of room and total_in < 2 ^ 64 at wrap 2.
   unit-d (F0b finding 4,           ): dliveh no longer pins pending = 0 at 42 / 57 (deflatePrime can leave output
   pending at INIT_STATE). Past the entry flush X3 has none anyway (pend_X3, from G3 and fp_drains) and keeps the fields
   the header steps read (X3_keeps). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_blocks after block_done, by flush *)
Definition bd_stg (f : Z) (X : deflate_state) : deflate_state :=
  if f =? 1 then tr_align X
  else if f =? 5 then X
  else if f =? 3 then bd_st X
  else tr_stored_block X None 0 0.

(* E14: D6S's live statuses and GZIP_STATE 57 (deflateResetKeep's status at wrap 2) *)
Definition dstat_liveh (st : Z) : Prop := dstat_live st \/ st = 57.

(* dliveg with flush 0..5 (same conjunct positions); FINISH_STATE pins flush = FINISH (f1's error is E7's) *)
Definition dliveh (ds : deflate_state) (f : Z) : Prop :=
  0 <= f <= 5
  /\ dstat_liveh (ds_status ds)
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ (ds_status ds = 666 -> f = 4)
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm ds) = 0)
  /\ ((ds_status ds = 42 -> (ds_wrap ds = 0 \/ ds_wrap ds = 1) /\ 0 <= ds_strstart ds < 2 ^ 31)
      /\ (ds_status ds = 57 -> ds_wrap ds = 2 /\ ds_gzhead ds = 0))
  /\ 0 <= ds_level ds <= 9 /\ 0 <= ds_strategy ds <= 4 /\ 9 <= ds_w_bits ds <= 15
  /\ -2 <= ds_wrap ds <= 2
  /\ 0 <= ds_pending ds < 2 ^ 31
  /\ cs_next_in (ds_strm ds) = 0
  /\ 0 <= cs_adler (ds_strm ds) < 2 ^ 32.

(* E14: the trailer by wrap (deflate_trailer: the crc32 and total_in, 8 bytes LSB first, at wrap 2; else D6S's
   putShortMSB pair of the adler) and the FINISH tail over it *)
Definition trl_stg (X : deflate_state) : deflate_state := if ds_wrap X =? 2 then tb_post X else trl_st X.

Definition live_tailg (f : Z) (X : deflate_state) : deflate_state * Z :=
  if negb (f =? 4) then (X, Z_OK)
  else if ds_wrap X <=? 0 then (X, Z_STREAM_END)
  else let X8 := flush_pending (trl_stg X) in (t2_st X8, if ds_pending X8 =? 0 then Z_STREAM_END else Z_OK).

Section Stages.
Variables (ds : deflate_state) (f : Z).

Definition X6dh : deflate_state := bd_stg f (X5g ds f).
Definition X6fh : deflate_state := flush_pending X6dh.
Definition X8h : deflate_state := flush_pending (trl_stg (X7g ds f)).
(* the RANK test's Z_BUF_ERROR return *)
Definition rank_err : bool :=
  (ds_pending ds =? 0) && (cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? 4).

Definition live_coreh : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds f)) =? 0) then (set_last_flush (X2 ds f) (-1), Z_OK)
  else if rank_err then err_return (X1 ds f) Z_BUF_ERROR
  else if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending (X4hg ds f) =? 0) then (set_last_flush (X4hg ds f) (-1), Z_OK)
  else if (ds_status ds =? 57) && negb (ds_pending (X4zg ds f) =? 0) then (set_last_flush (X4zg ds f) (-1), Z_OK)
  else if blocks_cond (X4g ds f) f then
    match BSg ds f with
    | finish_done => live_tailg f (X6g ds f)
    | block_done => (if cs_avail_out (ds_strm X6fh) =? 0 then set_last_flush X6fh (-1) else X6fh, Z_OK)
    | _ => (if cs_avail_out (ds_strm (X6g ds f)) =? 0 then set_last_flush (X6g ds f) (-1) else X6g ds f, Z_OK)
    end
  else if f =? 0 then (X4g ds f, Z_OK) else live_tailg f (X4g ds f).

End Stages.

End FXG.
Global Strategy expand [bd_stg trl_stg live_tailg X6dh X6fh X8h rank_err live_coreh].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* E14: Defl6g_M's G4g / G7g with the gzip header's "no early return" *)
Definition G4h (ds : deflate_state) (f : Z) : Prop :=
  G4g ds f /\ (ds_status ds = 57 -> ds_pending (X4zg ds f) = 0).
Definition G7h (ds : deflate_state) (f : Z) : Prop :=
  G4h ds f /\ ((blocks_cond (X4g ds f) f = false /\ f <> 0) \/ (blocks_cond (X4g ds f) f = true /\ BSg ds f = finish_done)).

Section Safe.
Variable CSAFE : deflate_state -> Z -> Prop.

(* dsafe6g over dliveh (same conjunct positions); the block_done clause by flush; E14: the header conjunct carries the
   gzip header's clause, the trailer clause is wrap-aware. unit-d (finding 4, r2): the header clauses and the X4g range
   clauses ask G3 (deflate() gets past the entry flush), since pending output may now be left at 42 / 57 *)
Definition dsafe6h (ds : deflate_state) (f : Z) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  dliveh ds f
  /\ (ds_pending ds <> 0 ->
        fp_pre6 PBL (X1 ds f)
        /\ 0 <= cs_avail_out (ds_strm (X2 ds f)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
        /\ ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds))
  /\ ((G3 ds f -> ds_status ds = 42 -> ds_wrap ds <> 0 ->
        2 <= PBL /\ fp_pre6 PBL (hdr_stg (X3 ds f))
        /\ 0 <= ds_pending (X4hg ds f) < 2 ^ 63 /\ ds_status (X4hg ds f) = 113)
      /\ (G3 ds f -> ds_status ds = 57 ->
        10 <= PBL /\ fp_pre6 PBL (gzip_s3_spec (X3 ds f))
        /\ 0 <= ds_pending (X4zg ds f) < 2 ^ 63 /\ ds_status (X4zg ds f) = 113))
  /\ (G3 ds f -> 0 <= cs_avail_in (ds_strm (X4g ds f)) < 2 ^ 31) /\ (G3 ds f -> 0 <= ds_lookahead (X4g ds f) < 2 ^ 31)
  /\ (G3 ds f -> 0 <= ds_status (X4g ds f) < 2 ^ 31)
  /\ (G3 ds f -> 0 <= ds_level (X4g ds f) <= 9) /\ (G3 ds f -> 0 <= ds_strategy (X4g ds f) <= 4)
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm (X3 ds f)) = 0)
  /\ - 2 ^ 31 <= ds_wrap (X3 ds f) < 2 ^ 31 /\ ds_wrap (X3 ds f) = ds_wrap ds
  /\ (G4h ds f -> blocks_cond (X4g ds f) f = true ->
        CSAFE (X4g ds f) f /\ 0 <= cs_avail_out (ds_strm (X5g ds f)) < 2 ^ 31
        /\ (BSg ds f = block_done ->
              (f <> 0 /\ f <> 4)
              /\ (f = 1 -> BINV PBL (X5g ds f) /\ ds_pending (tr_align (X5g ds f)) <= PBL)
              /\ (f <> 1 -> f <> 5 -> BINV PBL (X5g ds f) /\ ds_pending (tr_stored_block (X5g ds f) None 0 0) <= PBL)
              /\ fp_pre6 PBL (X6dh ds f) /\ 0 <= cs_avail_out (ds_strm (X6fh ds f)) < 2 ^ 31
              /\ (f = 3 -> 0 <= ds_lookahead (X5g ds f) < 2 ^ 31)))
  /\ (G7h ds f ->
        -2 <= ds_wrap (X7g ds f) <= 2
        /\ 0 <= ds_pending (X7g ds f) /\ ds_pending (X7g ds f) + 4 <= PBL /\ 0 <= cs_adler (ds_strm (X7g ds f)) < 2 ^ 32
        /\ (f = 4 -> 0 < ds_wrap (X7g ds f) ->
              fp_pre6 PBL (trl_stg (X7g ds f))
              /\ ds_wrap (X8h ds f) = ds_wrap (X7g ds f) /\ 0 <= ds_pending (X8h ds f) < 2 ^ 63
              /\ 0 <= cs_total_in (ds_strm (X7g ds f))
              /\ (ds_wrap (X7g ds f) = 2 -> ds_pending (X7g ds f) + 8 <= PBL /\ cs_total_in (ds_strm (X7g ds f)) < 2 ^ 64)))
  /\ 0 <= arr_len (cs_input (ds_strm ds)).
End Safe.

End FXG.
Global Strategy expand [dliveh G4h G7h dsafe6h].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ===== the trailer's wrap ===== *)

Lemma wrap_put_byte : forall s c, ds_wrap (put_byte s c) = ds_wrap s.
Proof. intros s c. destruct s; reflexivity. Qed.

Lemma wrap_trl_stg : forall X, ds_wrap (trl_stg X) = ds_wrap X.
Proof.
  intros X. unfold trl_stg. destruct (ds_wrap X =? 2).
  - unfold tb_post. cbv zeta. rewrite !wrap_put_byte. reflexivity.
  - unfold trl_st. destruct X; reflexivity.
Qed.

Lemma wrap_X8h : forall ds f, ds_wrap (X8h ds f) = ds_wrap (X7g ds f).
Proof.
  intros ds f. unfold X8h. rewrite (proj1 (proj2 (proj2 (proj2 (RefDeflateHdr4.flush_pending_keeps _))))).
  apply wrap_trl_stg.
Qed.

(* ===== the entry flush (finding 4: dliveh no longer pins pending = 0 at 42 / 57) ===== *)

(* flush_pending empties the pending buffer whenever it leaves room in the output *)
Lemma fp_drains : forall X, 0 <= ds_pending (tr_flush_bits X) < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm (tr_flush_bits X)) ->
  cs_avail_out (ds_strm (flush_pending X)) <> 0 -> ds_pending (flush_pending X) = 0.
Proof.
  intros X. unfold flush_pending. cbv zeta. generalize (tr_flush_bits X). intros s Hp Ha.
  rewrite wrap32_mod, (Z.mod_small (ds_pending s)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s)) as [Hl|Hl].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [H0|H0]; intros Hn; exfalso; apply Hn; [exact H0|].
    match goal with |- context [if ?c then _ else _] => destruct c end;
      rewrite ?DeflateSetters.strm_set_pending_out, DeflateSetters.strm_set_pending, DeflateSetters.strm_set_strm,
        DeflateSetters.cs_avail_out_cset_avail_out, DeflateSetters.cs_avail_out_cset_total_out, DeflateSetters.cs_avail_out_cs_emit;
      lia.
  - destruct (Z.eqb_spec (ds_pending s) 0) as [H0|H0]; intros _; [exact H0|].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end;
      rewrite ?DeflateSetters.pending_set_pending_out, DeflateSetters.pending_set_pending in *;
      rewrite ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_pending_out in *; lia.
Qed.

(* past the entry flush (G3), X3 has no pending output, whatever ds had *)
Lemma pend_X3 : forall PBL ds f, G3 ds f -> (ds_pending ds <> 0 -> fp_pre6 PBL (X1 ds f)) -> ds_pending (X3 ds f) = 0.
Proof.
  intros PBL ds f HG3 Hfp. unfold X3.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [H0|H0]; cbv beta iota.
  - unfold X1. rewrite DeflateSetters.pending_set_last_flush. exact H0.
  - pose proof (HG3 H0) as Hn. unfold X3 in Hn. rewrite (proj2 (Z.eqb_neq _ _) H0) in Hn. cbv beta iota in Hn.
    destruct (Hfp H0) as (_ & Hp & Hp31 & _ & _ & Ha & _).
    unfold X2 in Hn |- *. apply fp_drains; [lia | lia | exact Hn].
Qed.

(* the fields X3 keeps from ds, flushed or not *)
Lemma X3_keeps : forall ds f,
  ds_status (X3 ds f) = ds_status ds /\ ds_wrap (X3 ds f) = ds_wrap ds /\ ds_strstart (X3 ds f) = ds_strstart ds
  /\ ds_w_bits (X3 ds f) = ds_w_bits ds /\ ds_level (X3 ds f) = ds_level ds /\ ds_strategy (X3 ds f) = ds_strategy ds
  /\ ds_gzhead (X3 ds f) = ds_gzhead ds /\ cs_adler (ds_strm (X3 ds f)) = cs_adler (ds_strm ds)
  /\ cs_avail_in (ds_strm (X3 ds f)) = cs_avail_in (ds_strm ds).
Proof.
  intros ds f. pose proof (X1_keeps ds f) as (K1s & K1w & _ & K1ss & K1wb & K1lv & K1sg & K1st).
  pose proof (DeflateSetters.gzhead_set_last_flush ds f) as K1gz. fold (X1 ds f) in K1gz.
  pose proof (RefDeflateHdr4.flush_pending_keeps (X1 ds f)) as (Fs & Fai & _ & Fw & Flv & Fsg & _ & Fss & Fgz & Fwb & Fad & _).
  unfold X3, X2. destruct (ds_pending ds =? 0); cbv beta iota;
    rewrite ?Fs, ?Fai, ?Fw, ?Flv, ?Fsg, ?Fss, ?Fgz, ?Fwb, ?Fad, K1s, K1w, K1ss, K1wb, K1lv, K1sg, K1gz, K1st;
    repeat split; reflexivity.
Qed.

(* ===== deflate_core = live_coreh ===== *)

(* D6S's bst_body for every flush *)
Lemma bst_bodyh : forall s f,
  blocks_body s f =
    (let X5 := fst (run_compress_func s f) in let bs := snd (run_compress_func s f) in let X6 := bst_st X5 bs in
     match bs with
     | finish_done => (X6, None)
     | block_done => (let X6f := flush_pending (bd_stg f X5) in
                      if cs_avail_out (ds_strm X6f) =? 0 then (set_last_flush X6f (-1), Some Z_OK) else (X6f, None))
     | _ => (if cs_avail_out (ds_strm X6) =? 0 then set_last_flush X6 (-1) else X6, Some Z_OK)
     end).
Proof.
  intros s f. unfold blocks_body. destruct (run_compress_func s f) as [X5 bs]. cbn [fst snd] in *.
  unfold bst_st. destruct bs; cbn [block_state_eqb orb]; try reflexivity.
  unfold bd_stg, Z_PARTIAL_FLUSH, Z_BLOCK, Z_FULL_FLUSH, bd_st.
  destruct (f =? 1); [reflexivity|]. destruct (f =? 5); cbn [negb]; [reflexivity|].
  destruct (f =? 3); reflexivity.
Qed.

(* E14: D6S's core_tail_live at any wrap (deflate_trailer's wrap-2 branch is tb_post) *)
Lemma core_tail_liveg : forall X f,
  (f = 4 -> 0 < ds_wrap X -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X)) ->
  core_tail X f = live_tailg f X.
Proof.
  intros X f H. unfold core_tail, live_tailg, Z_FINISH.
  destruct (Z.eqb_spec f 4) as [Ef|Ef]; cbn [negb]; [| peq].
  destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [peq|].
  destruct (H Ef Hw) as (Ha & Ht).
  rewrite (deflate_trailer_eq X Ha Ht). cbv zeta. unfold trl_stg.
  destruct (ds_wrap X =? 2).
  - rewrite pending_td_post, t2_st_td. destruct (ds_pending (flush_pending (tb_post X)) =? 0); peq.
  - rewrite trl_st_eq, pending_td_post, t2_st_td. destruct (ds_pending (flush_pending (trl_st X)) =? 0); peq.
Qed.

Lemma blocks_liveh : forall X f,
  (blocks_cond X f = true -> snd (run_compress_func X f) = block_done -> f <> 4) ->
  (let X7 := if blocks_cond X f then bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)) else X in
   ((blocks_cond X f = false /\ f <> 0) \/ (blocks_cond X f = true /\ snd (run_compress_func X f) = finish_done)) ->
   f = 4 -> 0 < ds_wrap X7 -> 0 <= cs_adler (ds_strm X7) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X7)) ->
  match blocks_or_idle X f with
  | FrontRet s' rc => (s', rc)
  | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
  | FrontIdle s' => core_tail s' f
  end
  = if blocks_cond X f then
      match snd (run_compress_func X f) with
      | finish_done => live_tailg f (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)))
      | block_done => (if cs_avail_out (ds_strm (flush_pending (bd_stg f (fst (run_compress_func X f))))) =? 0
                       then set_last_flush (flush_pending (bd_stg f (fst (run_compress_func X f)))) (-1)
                       else flush_pending (bd_stg f (fst (run_compress_func X f))), Z_OK)
      | _ => (if cs_avail_out (ds_strm (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)))) =? 0
              then set_last_flush (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f))) (-1)
              else bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)), Z_OK)
      end
    else if f =? 0 then (X, Z_OK) else live_tailg f X.
Proof.
  intros X f Hbd Htr. unfold blocks_or_idle, Z_NO_FLUSH. cbv zeta in Htr.
  destruct (blocks_cond X f) eqn:Ebc.
  - rewrite (bst_bodyh X f). cbv zeta.
    destruct (snd (run_compress_func X f)) eqn:Ebs; [peq | | peq |].
    + pose proof (Hbd eq_refl eq_refl) as Ef4.
      destruct (cs_avail_out (ds_strm (flush_pending (bd_stg f (fst (run_compress_func X f))))) =? 0) eqn:Eao; [peq|].
      unfold core_tail, Z_FINISH. rewrite (proj2 (Z.eqb_neq f 4) Ef4). cbn [negb]. peq.
    + cbv beta iota zeta. apply (core_tail_liveg _ f). intros Ef Hw. exact (Htr (or_intror (conj eq_refl eq_refl)) Ef Hw).
  - destruct (Z.eqb_spec f 0) as [Ef0|Ef0]; [peq|]. apply (core_tail_liveg _ f). intros Ef Hw. exact (Htr (or_introl (conj eq_refl Ef0)) Ef Hw).
Qed.

(* ===== Defl6g_M's precondition gives this one (the level-6 adapter's step) ===== *)

Lemma dliveg_h : forall ds f, dliveg ds f -> dliveh ds f.
Proof.
  intros ds f (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  refine (conj _ (conj (or_introl A2) (conj A3 (conj A4 (conj (fun E => A5 (A6 E)) (conj A6 (conj (conj _ _)
           (conj A8 (conj A9 (conj A10 (conj _ (conj A12 (conj A13 A14))))))))))))).
  - lia.
  - intros E. destruct (A7 E) as (W & _ & S). exact (conj W S).
  - intros E. exfalso. destruct A2 as [E'|[E'|E']]; lia.
  - lia.
Qed.

Lemma rank_err_g : forall ds f, dliveg ds f -> rank_err ds f = false.
Proof.
  intros ds f (_ & _ & _ & _ & A5 & _). unfold rank_err.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm ds)) 0) as [E|E].
  - rewrite (proj2 (Z.eqb_eq f 4) (A5 E)). cbn [negb]. rewrite andb_false_r. reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma dsafe6g_h : forall CSAFE ds f, dsafe6g CSAFE ds f -> dsafe6h CSAFE ds f.
Proof.
  intros CSAFE ds f (HL & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  assert (N57 : ds_status ds <> 57) by (pose proof HL as (_ & A2 & _); destruct A2 as [E|[E|E]]; lia).
  assert (EG4 : G4h ds f -> G4g ds f) by (intros [H _]; exact H).
  assert (EG7 : G7h ds f -> G7g ds f) by (intros [[H _] Hc]; exact (conj H Hc)).
  refine (conj (dliveg_h ds f HL) (conj Hf2 (conj (conj (fun _ => Hh) _) (conj (fun _ => Hai4) (conj (fun _ => Hlk4)
           (conj (fun _ => Hst4) (conj (fun _ => Hlv4) (conj (fun _ => Hsg4)
           (conj Hai3 (conj Hw3 (conj Hw3' (conj _ (conj _ Hil))))))))))))).
  - intros _ E. exfalso. exact (N57 E).
  - intros HG Hb. destruct (Hblk (EG4 HG) Hb) as (Hs & Ho & Hd). split; [exact Hs|]. split; [exact Ho|].
    intros Hbd. destruct (Hd Hbd) as (F3 & HBI & Hrm & Hfp & Hao & Hlk).
    assert (E : X6dh ds f = X6dg ds f).
    { unfold X6dh, X6dg, bd_stg.
      rewrite (proj2 (Z.eqb_neq f 1) ltac:(lia)), (proj2 (Z.eqb_neq f 5) ltac:(lia)), (proj2 (Z.eqb_eq f 3) F3).
      reflexivity. }
    split; [lia|]. split; [intros E1; lia|]. split; [intros _ _; exact (conj HBI Hrm)|].
    split; [rewrite E; exact Hfp|]. split; [unfold X6fh; rewrite E; exact Hao|].
    intros _. exact Hlk.
  - intros HG. destruct (Htl (EG7 HG)) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr).
    assert (W2 : ds_wrap (X7g ds f) <> 2) by lia.
    assert (ET : trl_stg (X7g ds f) = trl_st (X7g ds f)) by (unfold trl_stg; rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
    assert (E8 : X8h ds f = X8g ds f) by (unfold X8h, X8g; rewrite ET; reflexivity).
    split; [lia|]. split; [exact Hp7|]. split; [exact Hp74|]. split; [exact Ha7|].
    intros Ef Hw. destruct (Htr Ef Hw) as (Hfp & _ & Hp8 & Hti).
    split; [rewrite ET; exact Hfp|]. split; [apply wrap_X8h|]. split; [rewrite E8; exact Hp8|]. split; [exact Hti|].
    intros E2. exfalso. exact (W2 E2).
Qed.

Section Live.
Variable CSAFE : deflate_state -> Z -> Prop.

Theorem core_liveh : forall ds f, dsafe6h CSAFE ds f -> deflate_core ds f = live_coreh ds f.
Proof.
  intros ds f HS.
  destruct HS as (HL & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct HL as (Hf & Hstat & Hao & Hai & Hf666 & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite deflate_core_front.
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec, deflateStateCheck, Z_BLOCK, Z_FINISH, FINISH_STATE, INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE.
    destruct Hstat as [[E|[E|E]]|E]; rewrite E; cbn [Z.eqb Pos.eqb orb negb andb];
      (replace (5 <? f) with false by (symmetry; apply Z.ltb_ge; lia));
      (replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia)); cbn [orb];
      (replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; lia)); try reflexivity.
    replace (f =? 4) with true by (symmetry; apply Z.eqb_eq; apply Hf666; exact E). reflexivity. }
  unfold front_spec. rewrite E1.
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds). fold (X2 ds f).
  change (cs_avail_in (ds_strm (X1 ds f))) with (cs_avail_in (ds_strm ds)).
  unfold live_coreh.
  assert (KX3 : forall s : deflate_state,
    ds_status s = ds_status ds -> cs_avail_in (ds_strm s) = cs_avail_in (ds_strm ds) ->
    (if (ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)
     then let '(s0, rc) := err_return s Z_BUF_ERROR in F2Ret s0 rc
     else if ds_status s =? FINISH_STATE then F2Fin s else F2Hdr s)
    = (if ds_status ds =? 666 then F2Fin s else F2Hdr s)).
  { intros s Es Ea. rewrite Es, Ea. unfold FINISH_STATE.
    destruct (Z.eqb_spec (ds_status ds) 666) as [E6|E6]; cbn [andb]; [| reflexivity].
    rewrite (proj2 (Z.eqb_eq _ _) (H666 E6)). reflexivity. }
  assert (TAIL : forall X3v : deflate_state, G3 ds f -> X3v = X3 ds f ->
    match match (if ds_status ds =? 666 then F2Fin X3v else F2Hdr X3v) with
          | F2Ret s' rc => FrontRet s' rc
          | F2Hdr s' => match f3_spec s' with (s'', Some rc) => FrontRet s'' rc | (s'', None) => blocks_or_idle s'' f end
          | F2Fin s' => blocks_or_idle s' f
          end with
    | FrontRet s' rc => (s', rc)
    | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
    | FrontIdle s' => core_tail s' f
    end
    = if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending (X4hg ds f) =? 0) then (set_last_flush (X4hg ds f) (-1), Z_OK)
      else if (ds_status ds =? 57) && negb (ds_pending (X4zg ds f) =? 0) then (set_last_flush (X4zg ds f) (-1), Z_OK)
      else if blocks_cond (X4g ds f) f then
        match BSg ds f with
        | finish_done => live_tailg f (X6g ds f)
        | block_done => (if cs_avail_out (ds_strm (X6fh ds f)) =? 0 then set_last_flush (X6fh ds f) (-1) else X6fh ds f, Z_OK)
        | _ => (if cs_avail_out (ds_strm (X6g ds f)) =? 0 then set_last_flush (X6g ds f) (-1) else X6g ds f, Z_OK)
        end
      else if f =? 0 then (X4g ds f, Z_OK) else live_tailg f (X4g ds f)).
  { intros X3v HG3 EX3.
    assert (E4 : X4g ds f = (if ds_status ds =? 42 then (if ds_wrap ds =? 0 then set_status X3v 113 else X4hg ds f)
                             else if ds_status ds =? 57 then X4zg ds f else X3v))
      by (unfold X4g; rewrite <- EX3; reflexivity).
    assert (E4h : X4hg ds f = flush_pending (hdr_stg X3v)) by (unfold X4hg; rewrite <- EX3; reflexivity).
    assert (E4z : X4zg ds f = flush_pending (gzip_s3_spec X3v)) by (unfold X4zg; rewrite <- EX3; reflexivity).
    assert (BL : forall X, G4h ds f -> X = X4g ds f ->
      match blocks_or_idle X f with
      | FrontRet s' rc => (s', rc)
      | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
      | FrontIdle s' => core_tail s' f
      end
      = if blocks_cond (X4g ds f) f then
          match BSg ds f with
          | finish_done => live_tailg f (X6g ds f)
          | block_done => (if cs_avail_out (ds_strm (X6fh ds f)) =? 0 then set_last_flush (X6fh ds f) (-1) else X6fh ds f, Z_OK)
          | _ => (if cs_avail_out (ds_strm (X6g ds f)) =? 0 then set_last_flush (X6g ds f) (-1) else X6g ds f, Z_OK)
          end
        else if f =? 0 then (X4g ds f, Z_OK) else live_tailg f (X4g ds f)).
    { intros X HG4 ->. unfold X6g, X6fh, X6dh, X5g, BSg. apply (blocks_liveh (X4g ds f) f).
      - intros Hb Hd. exact (proj2 (proj1 (proj2 (proj2 (Hblk HG4 Hb)) Hd))).
      - cbv zeta. fold (X5g ds f) (BSg ds f). fold (X6g ds f). fold (X7g ds f). intros Hcase Ef Hw.
        destruct (Htl (conj HG4 Hcase)) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr).
        destruct (Htr Ef Hw) as (_ & _ & _ & Hti & _). split; [exact Ha7 | exact Hti]. }
    pose proof (X1_keeps ds f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
    assert (SX3 : ds_status X3v = ds_status ds).
    { rewrite EX3. unfold X3. destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq|Hq]; [exact K1s | exact (proj1 (proj2 (proj2 (proj2 (Hf2 Hq)))))]. }
    destruct Hstat as [[E42|[E113|E666]]|E57].
    + rewrite E42 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      destruct (proj1 H42 E42) as (Hw01 & Hss).
      (* finding 4: pending may be nonzero at 42; X3 (then the flushed X2) still keeps w_bits and the adler *)
      pose proof (X3_keeps ds f) as (_ & _ & _ & WB3 & _ & _ & _ & AD3 & _).
      assert (WX3 : ds_wrap X3v = ds_wrap ds) by (rewrite EX3; exact Hw3').
      unfold f3_spec. rewrite SX3. unfold INIT_STATE. cbn [Z.eqb Pos.eqb andb].
      destruct (Z.eqb_spec (ds_wrap ds) 0) as [W0|W0].
      * (* E16: a raw stream skips the header; status 113 *)
        rewrite WX3, W0. cbn [Z.eqb Pos.eqb negb andb].
        replace (ds_status (set_status X3v BUSY_STATE)) with 113 by reflexivity. unfold GZIP_STATE. cbn [Z.eqb Pos.eqb].
        apply BL; [split; [split; [exact HG3 | intros _ Hc; exfalso; exact (Hc W0)] | intros E; rewrite E42 in E; discriminate E]|].
        rewrite E4, E42. cbn [Z.eqb Pos.eqb]. try rewrite (proj2 (Z.eqb_eq _ _) W0). reflexivity.
      * replace (ds_wrap X3v =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite WX3; exact W0). cbn [andb Z.eqb Pos.eqb].
        replace (ds_wrap ds =? 0) with false by (symmetry; apply Z.eqb_neq; exact W0). cbn [negb andb].
        rewrite SX3. cbn [Z.eqb Pos.eqb].
        rewrite deflate_zlib_header_spec.
        rewrite (hdr_stg_eqg X3v) by (rewrite EX3, ?WB3, ?AD3; first [assumption | lia]).
        rewrite <- E4h. cbv zeta.
        destruct (Z.eqb_spec (ds_pending (X4hg ds f)) 0) as [Hq|Hq]; cbn [negb].
        -- destruct (proj1 Hh HG3 E42 W0) as (_ & _ & _ & Hs113). rewrite Hs113. unfold GZIP_STATE. cbn [Z.eqb Pos.eqb].
           apply BL; [split; [split; [exact HG3 | intros _ _; exact Hq] | intros E; rewrite E42 in E; discriminate E]|].
           rewrite E4, E42, Z.eqb_refl.
           try rewrite (proj2 (Z.eqb_neq _ _) W0). cbv beta iota. reflexivity.
        -- peq.
    + rewrite E113 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      unfold f3_spec. rewrite SX3. unfold INIT_STATE, GZIP_STATE. cbn [Z.eqb Pos.eqb andb].
      rewrite SX3. cbn [Z.eqb Pos.eqb andb]. rewrite SX3. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E] | intros E; rewrite E113 in E; discriminate E]|].
      rewrite E4, E113. cbn [Z.eqb Pos.eqb]. reflexivity.
    + rewrite E666 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E] | intros E; rewrite E666 in E; discriminate E]|].
      rewrite E4, E666. cbn [Z.eqb Pos.eqb]. reflexivity.
    + (* E14: status 57, the gzip header (deflate_gzip_header), then the early return or the block test *)
      rewrite E57 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      unfold f3_spec. rewrite SX3. unfold INIT_STATE, GZIP_STATE. cbn [Z.eqb Pos.eqb andb].
      repeat (rewrite SX3; cbn [Z.eqb Pos.eqb andb]).
      rewrite deflate_gzip_header_spec. rewrite <- E4z. cbv zeta.
      destruct (Z.eqb_spec (ds_pending (X4zg ds f)) 0) as [Hq|Hq]; cbn [negb].
      * apply BL; [split; [split; [exact HG3 | intros E; rewrite E57 in E; discriminate E] | intros _; exact Hq]|].
        rewrite E4, E57. cbn [Z.eqb Pos.eqb]. reflexivity.
      * peq. }
  unfold rank_err.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hp0|Hp0]; cbn [negb andb].
  - destruct ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? Z_FINISH)) eqn:ER.
    + (* the RANK test's Z_BUF_ERROR *)
      replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? 4)) with true
        by (rewrite <- ER; reflexivity).
      unfold err_return. peq.
    + replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? 4)) with false
        by (rewrite <- ER; reflexivity).
      rewrite (KX3 (X1 ds f) eq_refl eq_refl).
      apply TAIL; [intros P; exfalso; exact (P Hp0)|]. unfold X3. rewrite (proj2 (Z.eqb_eq _ _) Hp0). cbv beta iota. reflexivity.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds f))) 0) as [Ho|Ho]; cbn [negb andb]; [peq|].
    destruct (Hf2 Hp0) as (_ & _ & _ & Es2 & Ea2).
    rewrite (KX3 (X2 ds f) Es2 Ea2).
    apply TAIL; [intros _; unfold X3; rewrite (proj2 (Z.eqb_neq _ _) Hp0); exact Ho|].
    unfold X3. rewrite (proj2 (Z.eqb_neq _ _) Hp0). cbv beta iota. reflexivity.
Qed.
End Live.
End FXG.
