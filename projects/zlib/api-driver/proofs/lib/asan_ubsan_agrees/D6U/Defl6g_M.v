(* deflate()'s model stages over every level and strategy (         , E3 dispatch;             's              , option (b)).
   The D6U-side generalisation of D6S/Defl6_M, which stays untouched (level 6 / strategy 0 there):
   - hdr_stg: the zlib header with its level flags (zhdr); D6S's hdr_st is its level 6 / strategy 0 instance.
   - X4hg .. X8g, live_coreg: D6S's stages over hdr_stg and the model's own block-function dispatch run_compress_func.
   - dsafe6g CSAFE: D6S's dsafe6 with the level 6 / strategy 0 pin replaced by level 0..9 / strategy 0..4; CSAFE is asked
     of the state the dispatched block function starts from. strat_safe builds CSAFE from the five functions' SAFEs.
   - core_liveg: deflate_core = live_coreg under dsafe6g.
           (E16 raw deflate,           ): wrap 0 too. At status 42 a raw stream skips the header (deflate.c:
   INIT_STATE && wrap == 0 -> BUSY_STATE), so X4g is set_status X3 113 there and the header clauses ask wrap <> 0;
   the wrap conjuncts are -1 .. 1.
           (E9d,           ,             's              ): every window size and memLevel. dliveg's w_bits pin is the
   range 9 .. 15, and at status 42 strstart is any value below 2 ^ 31 (a preset dictionary, deflateSetDictionary);
   hdr_stg is the model's own zlib header zl_s3 X (zhdr X) (the PRESET_DICT bit and the dictionary's adler included);
   the block_done clause no longer pins hash_size = w_size = 32768 (CLEAR_HASH reads hash_size from the state).
           (E14 gzip wrapper,           ): X4g's status-57 branch X4zg (the gzip header, gzhead == NULL, then
   flush_pending), which Defl6h_M's wrap-2 coverage uses; dliveg / dsafe6g keep statuses 42 / 113 / 666, wraps -1 .. 1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* D6S's dlive with the level 6 / strategy 0 pin replaced by the model's ranges (same conjunct positions). *)
Definition dliveg (ds : deflate_state) (f : Z) : Prop :=
  (f = 0 \/ f = 3 \/ f = 4)
  /\ dstat_live (ds_status ds)
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ (cs_avail_in (ds_strm ds) = 0 -> f = 4)
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm ds) = 0)
  /\ (ds_status ds = 42 -> (ds_wrap ds = 0 \/ ds_wrap ds = 1) /\ ds_pending ds = 0 /\ 0 <= ds_strstart ds < 2 ^ 31)
  /\ 0 <= ds_level ds <= 9 /\ 0 <= ds_strategy ds <= 4 /\ 9 <= ds_w_bits ds <= 15
  /\ -1 <= ds_wrap ds <= 1
  /\ 0 <= ds_pending ds < 2 ^ 31
  /\ cs_next_in (ds_strm ds) = 0
  /\ 0 <= cs_adler (ds_strm ds) < 2 ^ 32.

(* The zlib header written at status 42 (deflate.c: putShortMSB(header), and after deflateSetDictionary the
   dictionary's adler as two more putShortMSB calls; then adler := 1, status := BUSY_STATE). *)
Definition hdr_stg (X : deflate_state) : deflate_state := zl_s3 X (zhdr X).

Section Stages.
Variables (ds : deflate_state) (f : Z).

Definition X4hg : deflate_state := flush_pending (hdr_stg (X3 ds f)).
(* E14: the gzip header written at status 57 (GZIP_STATE, gzhead == NULL), then flush_pending *)
Definition X4zg : deflate_state := flush_pending (gzip_s3_spec (X3 ds f)).
Definition X4g : deflate_state :=
  if ds_status ds =? 42 then (if ds_wrap ds =? 0 then set_status (X3 ds f) 113 else X4hg)
  else if ds_status ds =? 57 then X4zg else X3 ds f.
(* the block function deflate() dispatches to *)
Definition X5g : deflate_state := fst (run_compress_func X4g f).
Definition BSg : block_state := snd (run_compress_func X4g f).
Definition X6g : deflate_state := bst_st X5g BSg.
Definition X6dg : deflate_state := bd_st X5g.
Definition X6fg : deflate_state := flush_pending X6dg.
Definition X7g : deflate_state := if blocks_cond X4g f then X6g else X4g.
Definition X8g : deflate_state := flush_pending (trl_st X7g).

Definition live_coreg : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds f)) =? 0) then (set_last_flush (X2 ds f) (-1), Z_OK)
  else if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending X4hg =? 0) then (set_last_flush X4hg (-1), Z_OK)
  else if blocks_cond X4g f then
    match BSg with
    | finish_done => live_tail f X6g
    | block_done => (if cs_avail_out (ds_strm X6fg) =? 0 then set_last_flush X6fg (-1) else X6fg, Z_OK)
    | _ => (if cs_avail_out (ds_strm X6g) =? 0 then set_last_flush X6g (-1) else X6g, Z_OK)
    end
  else if f =? 0 then (X4g, Z_OK) else live_tail f X4g.

End Stages.

End FXG.
Global Strategy expand [hdr_stg X4hg X4zg X4g X5g BSg X6g X6dg X6fg X7g X8g live_coreg].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition G4g (ds : deflate_state) (f : Z) : Prop :=
  G3 ds f /\ (ds_status ds = 42 -> ds_wrap ds <> 0 -> ds_pending (X4hg ds f) = 0).
Definition G7g (ds : deflate_state) (f : Z) : Prop :=
  G4g ds f /\ ((blocks_cond (X4g ds f) f = false /\ f <> 0) \/ (blocks_cond (X4g ds f) f = true /\ BSg ds f = finish_done)).

Section Safe.
Variable CSAFE : deflate_state -> Z -> Prop.

(* D6S's dsafe6 over the generalised stages (same conjunct positions). *)
Definition dsafe6g (ds : deflate_state) (f : Z) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  dliveg ds f
  /\ (ds_pending ds <> 0 ->
        fp_pre6 PBL (X1 ds f)
        /\ 0 <= cs_avail_out (ds_strm (X2 ds f)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
        /\ ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds))
  /\ (ds_status ds = 42 -> ds_wrap ds <> 0 ->
        2 <= PBL /\ fp_pre6 PBL (hdr_stg (X3 ds f))
        /\ 0 <= ds_pending (X4hg ds f) < 2 ^ 63 /\ ds_status (X4hg ds f) = 113)
  /\ 0 <= cs_avail_in (ds_strm (X4g ds f)) < 2 ^ 31 /\ 0 <= ds_lookahead (X4g ds f) < 2 ^ 31 /\ 0 <= ds_status (X4g ds f) < 2 ^ 31
  /\ 0 <= ds_level (X4g ds f) <= 9 /\ 0 <= ds_strategy (X4g ds f) <= 4
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm (X3 ds f)) = 0)
  /\ - 2 ^ 31 <= ds_wrap (X3 ds f) < 2 ^ 31 /\ ds_wrap (X3 ds f) = ds_wrap ds
  /\ (G4g ds f -> blocks_cond (X4g ds f) f = true ->
        CSAFE (X4g ds f) f /\ 0 <= cs_avail_out (ds_strm (X5g ds f)) < 2 ^ 31
        /\ (BSg ds f = block_done ->
              f = 3 /\ BINV PBL (X5g ds f) /\ ds_pending (tr_stored_block (X5g ds f) None 0 0) <= PBL
              /\ fp_pre6 PBL (X6dg ds f) /\ 0 <= cs_avail_out (ds_strm (X6fg ds f)) < 2 ^ 31
              /\ 0 <= ds_lookahead (X5g ds f) < 2 ^ 31))
  /\ (G7g ds f ->
        -1 <= ds_wrap (X7g ds f) <= 1
        /\ 0 <= ds_pending (X7g ds f) /\ ds_pending (X7g ds f) + 4 <= PBL /\ 0 <= cs_adler (ds_strm (X7g ds f)) < 2 ^ 32
        /\ (f = 4 -> 0 < ds_wrap (X7g ds f) ->
              fp_pre6 PBL (trl_st (X7g ds f))
              /\ (ds_wrap (X8g ds f) = 1 \/ ds_wrap (X8g ds f) = -1) /\ 0 <= ds_pending (X8g ds f) < 2 ^ 63
              /\ 0 <= cs_total_in (ds_strm (X7g ds f))))
  /\ 0 <= arr_len (cs_input (ds_strm ds)).
End Safe.

(* CSAFE from the five block functions' SAFEs, in run_compress_func's order. *)
Definition strat_safe (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop) (X : deflate_state) (f : Z) : Prop :=
  if ds_level X =? 0 then STS X f
  else if ds_strategy X =? Z_HUFFMAN_ONLY then HUS X f
  else if ds_strategy X =? Z_RLE then RLS X f
  else if ds_level X <=? 3 then FAS X f
  else SLS X f.

End FXG.
Global Strategy expand [dliveg G4g G7g dsafe6g].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* E16: X3 keeps the stream's wrap (dsafe6g's conjunct after the wrap range) *)
Lemma X3_wrap : forall ds f, ds_wrap (X3 ds f) = ds_wrap ds.
Proof.
  intros ds f. unfold X3. destruct (ds_pending ds =? 0).
  - exact (proj1 (proj2 (X1_keeps ds f))).
  - unfold X2. rewrite (proj1 (proj2 (proj2 (proj2 (RefDeflateHdr4.flush_pending_keeps (X1 ds f)))))).
    exact (proj1 (proj2 (X1_keeps ds f))).
Qed.

(* ===== the header ===== *)

(* zhdr at 15 window bits and no dictionary, by level flags: 0x7801, 0x785e, 0x789c, 0x78da. *)
Lemma zhdr15_val : forall X, ds_w_bits X = 15 -> ds_strstart X = 0 ->
  zhdr X = if (2 <=? ds_strategy X) || (ds_level X <? 2) then 30721
           else if ds_level X <? 6 then 30814 else if ds_level X =? 6 then 30876 else 30938.
Proof.
  intros X Hw Hs. unfold zhdr, zhdr0, Z_HUFFMAN_ONLY. rewrite Hw, Hs. cbv zeta. cbn [Z.eqb negb].
  destruct ((2 <=? ds_strategy X) || (ds_level X <? 2)); [reflexivity|].
  destruct (ds_level X <? 6); [reflexivity|]. destruct (ds_level X =? 6); reflexivity.
Qed.

Lemma zhdr15_hi : forall X, ds_w_bits X = 15 -> ds_strstart X = 0 -> zhdr X / 2 ^ 8 = 120.
Proof.
  intros X Hw Hs. rewrite (zhdr15_val X Hw Hs).
  destruct ((2 <=? ds_strategy X) || (ds_level X <? 2)); [reflexivity|].
  destruct (ds_level X <? 6); [reflexivity|]. destruct (ds_level X =? 6); reflexivity.
Qed.

Lemma zhdr15_range : forall X, ds_w_bits X = 15 -> ds_strstart X = 0 -> 30721 <= zhdr X <= 30938.
Proof.
  intros X Hw Hs. rewrite (zhdr15_val X Hw Hs).
  destruct ((2 <=? ds_strategy X) || (ds_level X <? 2)); [lia|].
  destruct (ds_level X <? 6); [lia|]. destruct (ds_level X =? 6); lia.
Qed.

(* the zlib header for every window size, level, strategy and preset dictionary (E9d) *)
Lemma hdr_stg_eqg : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  zlib_s3_spec X = hdr_stg X.
Proof. intros X Hw Ha. exact (zlib_s3_spec_eq X Hw Ha). Qed.

(* D6S's hdr_st_eq for any level / strategy (hdr_stg_eqg at 15 window bits and no dictionary). *)
Lemma hdr_stg_eq : forall X,
  ds_pending X = 0 -> ds_strstart X = 0 -> ds_w_bits X = 15 -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  zlib_s3_spec X = hdr_stg X.
Proof. intros X _ _ Hw Ha. apply hdr_stg_eqg; [lia | exact Ha]. Qed.

(* ===== deflate_core = live_coreg ===== *)

Lemma blocks_liveg : forall X f,
  (blocks_cond X f = true -> snd (run_compress_func X f) = block_done -> f = 3) ->
  (let X7 := if blocks_cond X f then bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)) else X in
   ((blocks_cond X f = false /\ f <> 0) \/ (blocks_cond X f = true /\ snd (run_compress_func X f) = finish_done)) ->
   f = 4 -> 0 < ds_wrap X7 -> 0 <= cs_adler (ds_strm X7) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X7) /\ (ds_wrap X7 = 1 \/ ds_wrap X7 = -1)) ->
  match blocks_or_idle X f with
  | FrontRet s' rc => (s', rc)
  | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
  | FrontIdle s' => core_tail s' f
  end
  = if blocks_cond X f then
      match snd (run_compress_func X f) with
      | finish_done => live_tail f (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)))
      | block_done => (if cs_avail_out (ds_strm (flush_pending (bd_st (fst (run_compress_func X f))))) =? 0
                       then set_last_flush (flush_pending (bd_st (fst (run_compress_func X f)))) (-1)
                       else flush_pending (bd_st (fst (run_compress_func X f))), Z_OK)
      | _ => (if cs_avail_out (ds_strm (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)))) =? 0
              then set_last_flush (bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f))) (-1)
              else bst_st (fst (run_compress_func X f)) (snd (run_compress_func X f)), Z_OK)
      end
    else if f =? 0 then (X, Z_OK) else live_tail f X.
Proof.
  intros X f Hbd Htr. unfold blocks_or_idle, Z_NO_FLUSH. cbv zeta in Htr.
  destruct (blocks_cond X f) eqn:Ebc.
  - rewrite (bst_body X f) by exact (Hbd eq_refl). cbv zeta.
    destruct (snd (run_compress_func X f)) eqn:Ebs; [peq | | peq |].
    + pose proof (Hbd eq_refl eq_refl) as Ef3.
      destruct (cs_avail_out (ds_strm (flush_pending (bd_st (fst (run_compress_func X f))))) =? 0) eqn:Eao; [peq|].
      unfold core_tail, Z_FINISH. rewrite Ef3. cbn [Z.eqb Pos.eqb negb]. peq.
    + cbv beta iota zeta. apply (core_tail_live _ f). intros Ef Hw. exact (Htr (or_intror (conj eq_refl eq_refl)) Ef Hw).
  - destruct (Z.eqb_spec f 0) as [Ef0|Ef0]; [peq|]. apply (core_tail_live _ f). intros Ef Hw. exact (Htr (or_introl (conj eq_refl Ef0)) Ef Hw).
Qed.

Section Live.
Variable CSAFE : deflate_state -> Z -> Prop.

Theorem core_liveg : forall ds f, dsafe6g CSAFE ds f -> deflate_core ds f = live_coreg ds f.
Proof.
  intros ds f HS.
  destruct HS as (HL & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct HL as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite deflate_core_front.
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec, deflateStateCheck, Z_BLOCK, Z_FINISH, FINISH_STATE, INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE.
    destruct Hstat as [E|[E|E]]; rewrite E; cbn [Z.eqb Pos.eqb orb negb andb];
      (replace (5 <? f) with false by (symmetry; apply Z.ltb_ge; lia));
      (replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia)); cbn [orb];
      (replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; lia)); try reflexivity.
    replace (f =? 4) with true by (symmetry; apply Z.eqb_eq; apply Haif; apply H666; exact E). reflexivity. }
  unfold front_spec. rewrite E1.
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds). fold (X2 ds f).
  change (cs_avail_in (ds_strm (X1 ds f))) with (cs_avail_in (ds_strm ds)).
  unfold live_coreg.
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
      else if blocks_cond (X4g ds f) f then
        match BSg ds f with
        | finish_done => live_tail f (X6g ds f)
        | block_done => (if cs_avail_out (ds_strm (X6fg ds f)) =? 0 then set_last_flush (X6fg ds f) (-1) else X6fg ds f, Z_OK)
        | _ => (if cs_avail_out (ds_strm (X6g ds f)) =? 0 then set_last_flush (X6g ds f) (-1) else X6g ds f, Z_OK)
        end
      else if f =? 0 then (X4g ds f, Z_OK) else live_tail f (X4g ds f)).
  { intros X3v HG3 EX3.
    assert (E4 : X4g ds f = (if ds_status ds =? 42 then (if ds_wrap ds =? 0 then set_status X3v 113 else X4hg ds f)
                             else if ds_status ds =? 57 then X4zg ds f else X3v))
      by (unfold X4g; rewrite <- EX3; reflexivity).
    assert (E4h : X4hg ds f = flush_pending (hdr_stg X3v)) by (unfold X4hg; rewrite <- EX3; reflexivity).
    assert (BL : forall X, G4g ds f -> X = X4g ds f ->
      match blocks_or_idle X f with
      | FrontRet s' rc => (s', rc)
      | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
      | FrontIdle s' => core_tail s' f
      end
      = if blocks_cond (X4g ds f) f then
          match BSg ds f with
          | finish_done => live_tail f (X6g ds f)
          | block_done => (if cs_avail_out (ds_strm (X6fg ds f)) =? 0 then set_last_flush (X6fg ds f) (-1) else X6fg ds f, Z_OK)
          | _ => (if cs_avail_out (ds_strm (X6g ds f)) =? 0 then set_last_flush (X6g ds f) (-1) else X6g ds f, Z_OK)
          end
        else if f =? 0 then (X4g ds f, Z_OK) else live_tail f (X4g ds f)).
    { intros X HG4 ->. unfold X6g, X6fg, X6dg, X5g, BSg. apply (blocks_liveg (X4g ds f) f).
      - intros Hb Hd. exact (proj1 (proj2 (proj2 (Hblk HG4 Hb)) Hd)).
      - cbv zeta. fold (X5g ds f) (BSg ds f). fold (X6g ds f). fold (X7g ds f). intros Hcase Ef Hw.
        destruct (Htl (conj HG4 Hcase)) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr).
        destruct (Htr Ef Hw) as (_ & _ & _ & Hti). split; [exact Ha7 | split; [exact Hti | left; lia]]. }
    pose proof (X1_keeps ds f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
    assert (SX3 : ds_status X3v = ds_status ds).
    { rewrite EX3. unfold X3. destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq|Hq]; [exact K1s | exact (proj1 (proj2 (proj2 (proj2 (Hf2 Hq)))))]. }
    destruct Hstat as [E42|[E113|E666]].
    + rewrite E42 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      destruct (H42 E42) as (Hw01 & Hp00 & Hss).
      assert (EX3' : X3v = X1 ds f) by (rewrite EX3; unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hp00); reflexivity).
      assert (WX3 : ds_wrap X3v = ds_wrap ds) by (rewrite EX3; exact Hw3').
      unfold f3_spec. rewrite SX3. unfold INIT_STATE. cbn [Z.eqb Pos.eqb andb].
      destruct (Z.eqb_spec (ds_wrap ds) 0) as [W0|W0].
      * (* E16: a raw stream skips the header; status 113 *)
        rewrite WX3, W0. cbn [Z.eqb Pos.eqb negb andb].
        replace (ds_status (set_status X3v BUSY_STATE)) with 113 by reflexivity. unfold GZIP_STATE. cbn [Z.eqb Pos.eqb].
        apply BL; [split; [exact HG3 | intros _ Hc; exfalso; exact (Hc W0)]|].
        rewrite E4, E42. cbn [Z.eqb Pos.eqb]. try rewrite (proj2 (Z.eqb_eq _ _) W0). reflexivity.
      * replace (ds_wrap X3v =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite WX3; exact W0). cbn [andb Z.eqb Pos.eqb].
        replace (ds_wrap ds =? 0) with false by (symmetry; apply Z.eqb_neq; exact W0). cbn [negb andb].
        rewrite SX3. cbn [Z.eqb Pos.eqb].
        rewrite deflate_zlib_header_spec.
        rewrite (hdr_stg_eqg X3v) by (rewrite EX3'; rewrite ?K1wb, ?K1st; first [assumption | lia]).
        rewrite <- E4h. cbv zeta.
        destruct (Z.eqb_spec (ds_pending (X4hg ds f)) 0) as [Hq|Hq]; cbn [negb].
        -- destruct (Hh E42 W0) as (_ & _ & _ & Hs113). rewrite Hs113. unfold GZIP_STATE. cbn [Z.eqb Pos.eqb].
           apply BL; [split; [exact HG3 | intros _ _; exact Hq]|]. rewrite E4, E42, Z.eqb_refl.
           try rewrite (proj2 (Z.eqb_neq _ _) W0). cbv beta iota. reflexivity.
        -- peq.
    + rewrite E113 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      unfold f3_spec. rewrite SX3. unfold INIT_STATE, GZIP_STATE. cbn [Z.eqb Pos.eqb andb].
      rewrite SX3. cbn [Z.eqb Pos.eqb andb]. rewrite SX3. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E]|]. rewrite E4, E113. cbn [Z.eqb Pos.eqb]. reflexivity.
    + rewrite E666 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E]|]. rewrite E4, E666. cbn [Z.eqb Pos.eqb]. reflexivity. }
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hp0|Hp0]; cbn [negb andb].
  - replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? Z_FINISH)) with false.
    2:{ symmetry. unfold Z_FINISH. destruct (Z.eqb_spec (cs_avail_in (ds_strm ds)) 0) as [Ea|Ea]; [| reflexivity].
        rewrite (proj2 (Z.eqb_eq _ _) (Haif Ea)). cbn. destruct (_ <=? _); reflexivity. }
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
