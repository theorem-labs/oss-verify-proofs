(*         (Part D, unit E, E15 W3,           ): deflate() with a gzip header record (spec/zmodel DeflateGz.deflate_core_g)
   in the stages the D6U walk takes when a gzip header is in progress: status 57 (GZIP_STATE) with a non-NULL gzhead,
   or one of the header states EXTRA / NAME / COMMENT / HCRC.
   - [deflate_core_g_front]: deflate_core_g through the front (f1 / f2) and the header states (f3g_spec), as        's
     DU/Zd/ZdDeqEarlyU (its text: D6U cannot load DU/Zd, which loads the driver's spec).
   - [hdr_x]: the header states from the state after the front (X3): GZIP_STATE's record branch, then EXTRA, NAME,
     COMMENT and HCRC; each may stop with [return Z_OK].
   - [live_blk f Y]: Defl6h_M.live_coreh's block part (deflate_blocks and the tail) from the state Y the header states
     leave; Defl6h_M.blocks_liveh gives it.
   - [live_corex] / [core_livex]: deflate_core_g = live_corex under [hsafe] (the front clauses as Defl6h_M.live_coreh,
     then hdr_x, then live_blk).
   - [bsafe_f]: the block part's precondition at the state Y the header states leave (X5f .. X8f, G7f on Y);
     [dlivex] / [dsafe6x]: deflate()'s precondition at a header status (Defl6h_M's dliveh / dsafe6h there), and
     [hsafe_of_dsafe6x].
   - [deflate_core_g_nohdr]: outside GZIP_STATE and the header states deflate_core_g is deflate_core, whatever gzhead
     is. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1
  DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DslModelEq.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ===================================================================== *)
(** ** deflate_core_g in phases (       's ZdDeqEarlyU text) *)
(* ===================================================================== *)

Definition from_comment (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_comment_state gzh s in
  match r with Some rc => (s, Some rc) | None => deflate_hcrc_state gzh s end.
Definition from_name (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_name_state gzh s in
  match r with Some rc => (s, Some rc) | None => from_comment gzh s end.
Definition from_extra (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_extra_state gzh s in
  match r with Some rc => (s, Some rc) | None => from_name gzh s end.

Definition f3g_spec (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
  let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  from_extra gzh s
  end end.

Definition front_spec_g (gzh : gz_header) (s : deflate_state) (flush : Z) : front_out :=
  match f1_spec s flush with
  | Some (s', rc) => FrontRet s' rc
  | None =>
    match f2_spec s flush with
    | F2Ret s' rc => FrontRet s' rc
    | F2Fin s' => blocks_or_idle s' flush
    | F2Hdr s' =>
      match f3g_spec gzh s' with
      | (s'', Some rc) => FrontRet s'' rc
      | (s'', None) => blocks_or_idle s'' flush
      end
    end
  end.

Lemma extra_other : forall gzh s, ds_status s <> EXTRA_STATE -> deflate_extra_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_extra_state. destruct (Z.eqb_spec (ds_status s) EXTRA_STATE); [contradiction | reflexivity]. Qed.
Lemma name_other : forall gzh s, ds_status s <> NAME_STATE -> deflate_name_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_name_state. destruct (Z.eqb_spec (ds_status s) NAME_STATE); [contradiction | reflexivity]. Qed.
Lemma comment_other : forall gzh s, ds_status s <> COMMENT_STATE -> deflate_comment_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_comment_state. destruct (Z.eqb_spec (ds_status s) COMMENT_STATE); [contradiction | reflexivity]. Qed.
Lemma hcrc_other : forall gzh s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE); [contradiction | reflexivity]. Qed.

Local Ltac tail_g flush s2 :=
  unfold blocks_or_idle, core_tail; rewrite (deflate_blocks_eq s2 flush);
  destruct (blocks_cond s2 flush); [destruct (blocks_body s2 flush) as [s3 [rc|]]; reflexivity|];
  unfold Z_NO_FLUSH, Z_FINISH; destruct (Z.eqb_spec flush 0) as [->|NZ]; reflexivity.

Local Ltac stages_g flush :=
  repeat (cbv beta iota zeta; match goal with
  | |- context [match ?x with Some _ => _ | None => _ end] => is_var x; destruct x
  | |- context [match ?x with (_, _) => _ end] =>
      lazymatch x with
      | deflate_blocks _ _ => fail
      | (_, _) => fail
      | _ => let a := fresh "a" in let b := fresh "b" in destruct x as [a b]
      end
  | |- context [if ?b then _ else _] =>
      lazymatch b with context [flush] => fail | true => fail | false => fail | _ => destruct b end
  end).

Theorem deflate_core_g_front : forall gzh s flush,
  deflate_core_g gzh s flush =
    match front_spec_g gzh s flush with
    | FrontRet s' rc => (s', rc)
    | FrontBlocks s' => let '(s2, r) := blocks_body s' flush in
                        match r with Some rc => (s2, rc) | None => core_tail s2 flush end
    | FrontIdle s' => core_tail s' flush
    end.
Proof.
  intros gzh s flush. unfold deflate_core_g, front_spec_g, f1_spec, f2_spec.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [reflexivity|].
  cbv beta iota zeta.
  Local Ltac fin_ne E6 :=
    rewrite E6; unfold FINISH_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.
  Local Ltac cont_g flush s0 :=
    destruct ((ds_status s0 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s0) =? 0)); [unfold err_return; reflexivity|];
    cbv beta iota zeta;
    destruct (Z.eqb_spec (ds_status s0) FINISH_STATE) as [E6|E6];
    [ assert (I0 : (ds_status s0 =? INIT_STATE) = false) by (rewrite E6; reflexivity);
      assert (G0 : (ds_status s0 =? GZIP_STATE) = false) by (rewrite E6; reflexivity);
      assert (F0 : (ds_status s0 =? FINISH_STATE) = true) by (rewrite E6; reflexivity);
      rewrite ?F0, ?I0; cbv beta iota zeta delta [andb]; rewrite ?I0, ?G0; cbv beta iota zeta;
      rewrite ?G0; cbv beta iota zeta;
      rewrite (extra_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (name_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (comment_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (hcrc_other _ s0) by fin_ne E6; cbv beta iota zeta;
      tail_g flush s0
    | unfold f3g_spec, from_extra, from_name, from_comment; cbv beta iota zeta; stages_g flush; cbv beta iota zeta;
      first [reflexivity | match goal with |- context [deflate_blocks ?x flush] => tail_g flush x end] ].
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); [reflexivity|].
    cbv beta iota zeta.
    set (s0 := flush_pending (set_last_flush s flush)). clearbody s0. cont_g flush s0.
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH));
      [unfold err_return; reflexivity|].
    cbv beta iota zeta.
    set (s0 := set_last_flush s flush). clearbody s0. cont_g flush s0.
Qed.

(* ===================================================================== *)
(** ** The header states from the state after the front, and the block part after them *)
(* ===================================================================== *)

(* f3g_spec on a state past INIT: GZIP_STATE's header (the record branch when gzhead <> 0), then EXTRA .. HCRC *)
Definition hdr_x (gzh : gz_header) (X : deflate_state) : deflate_state * option Z :=
  let '(s, r) := if Z.eqb (ds_status X) GZIP_STATE then deflate_gzip_header_g gzh X else (X, None) in
  match r with Some rc => (s, Some rc) | None => from_extra gzh s end.

Lemma f3g_hdr_x : forall gzh X, ds_status X <> INIT_STATE -> f3g_spec gzh X = hdr_x gzh X.
Proof.
  intros gzh X H. unfold f3g_spec, hdr_x. rewrite (proj2 (Z.eqb_neq _ _) H). cbv beta iota zeta delta [andb].
  rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.

(* Defl6h_M.live_coreh's block part from the state Y at the block test *)
Definition live_blk (f : Z) (Y : deflate_state) : deflate_state * Z :=
  if blocks_cond Y f then
    match snd (run_compress_func Y f) with
    | finish_done => live_tailg f (bst_st (fst (run_compress_func Y f)) (snd (run_compress_func Y f)))
    | block_done => (if cs_avail_out (ds_strm (flush_pending (bd_stg f (fst (run_compress_func Y f))))) =? 0
                     then set_last_flush (flush_pending (bd_stg f (fst (run_compress_func Y f)))) (-1)
                     else flush_pending (bd_stg f (fst (run_compress_func Y f))), Z_OK)
    | _ => (if cs_avail_out (ds_strm (bst_st (fst (run_compress_func Y f)) (snd (run_compress_func Y f)))) =? 0
            then set_last_flush (bst_st (fst (run_compress_func Y f)) (snd (run_compress_func Y f))) (-1)
            else bst_st (fst (run_compress_func Y f)) (snd (run_compress_func Y f)), Z_OK)
    end
  else if f =? 0 then (Y, Z_OK) else live_tailg f Y.

(* blocks_liveh's two side conditions on Y *)
Definition blk_ok (f : Z) (Y : deflate_state) : Prop :=
  (blocks_cond Y f = true -> snd (run_compress_func Y f) = block_done -> f <> 4)
  /\ (let X7 := if blocks_cond Y f then bst_st (fst (run_compress_func Y f)) (snd (run_compress_func Y f)) else Y in
      ((blocks_cond Y f = false /\ f <> 0) \/ (blocks_cond Y f = true /\ snd (run_compress_func Y f) = finish_done)) ->
      f = 4 -> 0 < ds_wrap X7 -> 0 <= cs_adler (ds_strm X7) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X7)).

Section Stages.
Variables (gzh : gz_header) (ds : deflate_state) (f : Z).

(* the header states from X3 (the state after the front's pending flush) *)
Definition HX : deflate_state * option Z := hdr_x gzh (X3 ds f).

Definition live_corex : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds f)) =? 0) then (set_last_flush (X2 ds f) (-1), Z_OK)
  else if rank_err ds f then err_return (X1 ds f) Z_BUF_ERROR
  else match HX with
       | (s, Some rc) => (s, rc)
       | (s, None) => live_blk f s
       end.

End Stages.
Global Strategy expand [hdr_x live_blk HX live_corex].

(* GZIP_STATE with a record, or a header state *)
Definition hstat (st : Z) : Prop := st = GZIP_STATE \/ st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE.

(* what the model split asks: a flush value, a header status, room for output, the front keeping status and avail_in,
   and blocks_liveh's conditions on the state the header states leave *)
Definition hsafe (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  0 <= f <= 5 /\ hstat (ds_status ds) /\ 0 < cs_avail_out (ds_strm ds)
  /\ (ds_pending ds <> 0 -> ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds))
  /\ (forall Y, HX gzh ds f = (Y, None) -> blk_ok f Y).

Theorem core_livex : forall gzh ds f, hsafe gzh ds f -> deflate_core_g gzh ds f = live_corex gzh ds f.
Proof.
  intros gzh ds f (Hf & Hst & Hao & Hf2 & Hblk).
  rewrite deflate_core_g_front.
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec, deflateStateCheck, Z_BLOCK, Z_FINISH, FINISH_STATE, INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE,
      COMMENT_STATE, HCRC_STATE, BUSY_STATE.
    unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst.
    destruct Hst as [E|[E|[E|[E|E]]]]; rewrite E; cbn [Z.eqb Pos.eqb orb negb andb];
      (replace (5 <? f) with false by (symmetry; apply Z.ltb_ge; lia));
      (replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia)); cbn [orb];
      (replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; lia)); reflexivity. }
  assert (N666 : ds_status ds <> FINISH_STATE)
    by (unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst; unfold FINISH_STATE; lia).
  assert (NI : ds_status ds <> INIT_STATE)
    by (unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst; unfold INIT_STATE; lia).
  unfold front_spec_g. rewrite E1.
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds). fold (X2 ds f).
  change (cs_avail_in (ds_strm (X1 ds f))) with (cs_avail_in (ds_strm ds)).
  unfold live_corex.
  assert (KX3 : forall s : deflate_state, ds_status s = ds_status ds ->
    (if (ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)
     then let '(s0, rc) := err_return s Z_BUF_ERROR in F2Ret s0 rc
     else if ds_status s =? FINISH_STATE then F2Fin s else F2Hdr s) = F2Hdr s).
  { intros s Es. rewrite Es, (proj2 (Z.eqb_neq _ _) N666). reflexivity. }
  assert (TAIL : forall X3v : deflate_state, X3v = X3 ds f -> ds_status X3v = ds_status ds ->
    match match F2Hdr X3v with
          | F2Ret s' rc => FrontRet s' rc
          | F2Hdr s' => match f3g_spec gzh s' with (s'', Some rc) => FrontRet s'' rc | (s'', None) => blocks_or_idle s'' f end
          | F2Fin s' => blocks_or_idle s' f
          end with
    | FrontRet s' rc => (s', rc)
    | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
    | FrontIdle s' => core_tail s' f
    end
    = match HX gzh ds f with (s, Some rc) => (s, rc) | (s, None) => live_blk f s end).
  { intros X3v EX3 SX3. cbv beta iota.
    rewrite (f3g_hdr_x gzh X3v) by (rewrite SX3; exact NI).
    unfold HX. rewrite <- EX3.
    destruct (hdr_x gzh X3v) as [Y [rc|]] eqn:EH; [reflexivity|].
    assert (HB : blk_ok f Y) by (apply Hblk; unfold HX; rewrite <- EX3; exact EH).
    destruct HB as (Hbd & Htr). unfold live_blk. exact (blocks_liveh Y f Hbd Htr). }
  unfold rank_err.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hp0|Hp0]; cbn [negb andb].
  - destruct ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? Z_FINISH)) eqn:ER.
    + replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? 4)) with true
        by (rewrite <- ER; reflexivity).
      unfold err_return. peq.
    + replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? 4)) with false
        by (rewrite <- ER; reflexivity).
      rewrite (KX3 (X1 ds f) eq_refl).
      apply TAIL; [unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hp0); reflexivity | reflexivity].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds f))) 0) as [Ho|Ho]; cbn [negb andb]; [peq|].
    destruct (Hf2 Hp0) as (Es2 & _).
    rewrite (KX3 (X2 ds f) Es2).
    apply TAIL; [unfold X3; rewrite (proj2 (Z.eqb_neq _ _) Hp0); reflexivity | exact Es2].
Qed.

(* ===================================================================== *)
(** ** The block part's precondition at the block test, and deflate()'s at a gzip header in progress *)
(* ===================================================================== *)

(* ===== the stages after the block test, from the state Y there (Defl6g_M's X5g .. and Defl6h_M's X6dh .. on Y) ===== *)
Definition X5f (f : Z) (Y : deflate_state) : deflate_state := fst (run_compress_func Y f).
Definition BSf (f : Z) (Y : deflate_state) : block_state := snd (run_compress_func Y f).
Definition X6f (f : Z) (Y : deflate_state) : deflate_state := Defl6_5_free.bst_st (X5f f Y) (BSf f Y).
Definition X6df (f : Z) (Y : deflate_state) : deflate_state := bd_stg f (X5f f Y).
Definition X6ff (f : Z) (Y : deflate_state) : deflate_state := flush_pending (X6df f Y).
Definition X7f (f : Z) (Y : deflate_state) : deflate_state := if RefDeflateHdr5.blocks_cond Y f then X6f f Y else Y.
Definition X8f (f : Z) (Y : deflate_state) : deflate_state := flush_pending (trl_stg (X7f f Y)).

(* Defl6h_M's G7h at the block test: no blocks and a flush, or blocks that finished *)
Definition G7f (f : Z) (Y : deflate_state) : Prop :=
  (RefDeflateHdr5.blocks_cond Y f = false /\ f <> 0)
  \/ (RefDeflateHdr5.blocks_cond Y f = true /\ BSf f Y = finish_done).

(* what dsafe6h asks of X4g ds f and the stages after it, asked of the state Y at the block test (the conjuncts the
   block part reads; PBL is the call's, from ds) *)
Definition bsafe_f (CSAFE : deflate_state -> Z -> Prop) (ds : deflate_state) (f : Z) (Y : deflate_state) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  0 <= f <= 5
  /\ 0 <= cs_avail_in (ds_strm Y) < 2 ^ 31 /\ 0 <= ds_lookahead Y < 2 ^ 31 /\ 0 <= ds_status Y < 2 ^ 31
  /\ 0 <= ds_level Y <= 9 /\ 0 <= ds_strategy Y <= 4
  /\ (RefDeflateHdr5.blocks_cond Y f = true ->
        CSAFE Y f /\ 0 <= cs_avail_out (ds_strm (X5f f Y)) < 2 ^ 31
        /\ (BSf f Y = block_done ->
              (f <> 0 /\ f <> 4)
              /\ (f = 1 -> BINV PBL (X5f f Y) /\ ds_pending (tr_align (X5f f Y)) <= PBL)
              /\ (f <> 1 -> f <> 5 -> BINV PBL (X5f f Y) /\ ds_pending (tr_stored_block (X5f f Y) None 0 0) <= PBL)
              /\ fp_pre6 PBL (X6df f Y) /\ 0 <= cs_avail_out (ds_strm (X6ff f Y)) < 2 ^ 31
              /\ (f = 3 -> 0 <= ds_lookahead (X5f f Y) < 2 ^ 31)))
  /\ (G7f f Y ->
        -2 <= ds_wrap (X7f f Y) <= 2
        /\ 0 <= ds_pending (X7f f Y) /\ ds_pending (X7f f Y) + 4 <= PBL /\ 0 <= cs_adler (ds_strm (X7f f Y)) < 2 ^ 32
        /\ (f = 4 -> 0 < ds_wrap (X7f f Y) ->
              fp_pre6 PBL (trl_stg (X7f f Y))
              /\ ds_wrap (X8f f Y) = ds_wrap (X7f f Y) /\ 0 <= ds_pending (X8f f Y) < 2 ^ 63
              /\ 0 <= cs_total_in (ds_strm (X7f f Y))
              /\ (ds_wrap (X7f f Y) = 2 -> ds_pending (X7f f Y) + 8 <= PBL /\ cs_total_in (ds_strm (X7f f Y)) < 2 ^ 64))).

(* ===== E15: deflate()'s precondition with a gzip header in progress ===== *)

(* Defl6h_M.dliveh at a header status, with the same conjunct positions: GZIP_STATE with a record or a header state;
   wrap 2 and a non-NULL gzhead in both (unit-d, finding 4: pending output allowed at 57, as in dliveh) *)
Definition dlivex (ds : deflate_state) (f : Z) : Prop :=
  0 <= f <= 5
  /\ hstat (ds_status ds)
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ (ds_status ds = 666 -> f = 4)
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm ds) = 0)
  /\ (ds_wrap ds = 2 /\ ds_gzhead ds <> 0)
  /\ 0 <= ds_level ds <= 9 /\ 0 <= ds_strategy ds <= 4 /\ 9 <= ds_w_bits ds <= 15
  /\ -2 <= ds_wrap ds <= 2
  /\ 0 <= ds_pending ds < 2 ^ 31
  /\ cs_next_in (ds_strm ds) = 0
  /\ 0 <= cs_adler (ds_strm ds) < 2 ^ 32.

(* the front's facts (dsafe6h's second conjunct), the block part's at the state the header states leave (bsafe_f),
   the last flush's range and no RANK-test error (as Defl6u_E8M.dsafe6uh), the input's length (dsafe6h's last) *)
Definition dsafe6x (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  dlivex ds f
  /\ (ds_pending ds <> 0 ->
        fp_pre6 PBL (X1 ds f)
        /\ 0 <= cs_avail_out (ds_strm (X2 ds f)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
        /\ ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds))
  /\ (forall Y, HX gzh ds f = (Y, None) -> bsafe_f CSAFE ds f Y)
  /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ rank_err ds f = false
  /\ 0 <= arr_len (cs_input (ds_strm ds)).

Lemma hsafe_of_dsafe6x : forall CSAFE gzh ds f, dsafe6x CSAFE gzh ds f -> hsafe gzh ds f.
Proof.
  intros CSAFE gzh ds f (HL & Hf2 & Hbs & _ & _).
  pose proof HL as (Hf & Hstat & Hao & _).
  split; [exact Hf|]. split; [exact Hstat|]. split; [lia|].
  split; [intros Hp; destruct (Hf2 Hp) as (_ & _ & _ & E1 & E2); exact (conj E1 E2)|].
  intros Y EY. destruct (Hbs Y EY) as (_ & _ & _ & _ & _ & _ & Hblk & Htl). split.
  - intros Hb Hd. exact (proj2 (proj1 (proj2 (proj2 (Hblk Hb)) Hd))).
  - cbv zeta. intros Hcase Ef Hw. destruct (Htl Hcase) as (_ & _ & _ & Ha7 & Htr).
    destruct (Htr Ef Hw) as (_ & _ & _ & Hti & _). split; [exact Ha7 | exact Hti].
Qed.

(* ===================================================================== *)
(** ** Outside the gzip header: deflate_core_g is deflate_core, whatever gzhead is *)
(* ===================================================================== *)

(*             's DU/Zd/ZdDeflGzU.deflate_core_g_null with the status in place of a Z_NULL gzhead: a state that is not
   at GZIP_STATE or a header state never reaches deflate_gzip_header_g (the zlib header leaves it busy) *)
Theorem deflate_core_g_nohdr : forall gzh s f, ds_status s <> GZIP_STATE ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_core_g gzh s f = deflate_core s f.
Proof.
  intros gzh s f N0 N1 N2 N3 N4.
  unfold deflate_core_g, deflate_core. cbv zeta.
  destruct (deflateStateCheck s || (Z_BLOCK <? f) || (f <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [reflexivity|].
  (* the pending / no-progress prefix: the same on both sides; it keeps the status *)
  match goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s2 r2] eqn:EP end.
  destruct r2 as [rc|]; [reflexivity|].
  assert (K2 : ds_status s2 = ds_status s).
  { clear - EP. revert EP.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      intros EP; try (unfold err_return in EP; discriminate EP);
      injection EP as <-; first [ reflexivity | rewrite DslModelEq.status_flush_pending; reflexivity ]. }
  destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)); [reflexivity|].
  set (s3 := if (ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0) then set_status s2 BUSY_STATE else s2).
  assert (K3 : ds_status s3 = BUSY_STATE \/ ds_status s3 = ds_status s).
  { unfold s3. destruct ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)); [left; reflexivity | right; exact K2]. }
  clearbody s3.
  (* the zlib header *)
  match goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s4 r4] eqn:EZ end.
  destruct r4 as [rc|]; [reflexivity|].
  assert (K4 : ds_status s4 = BUSY_STATE \/ ds_status s4 = ds_status s).
  { revert EZ. destruct (ds_status s3 =? INIT_STATE); intros EZ.
    - left. pose proof (proj2 (DslModelEq.deflate_zlib_header_facts s3)) as H. rewrite EZ in H. exact H.
    - injection EZ as <-. exact K3. }
  (* not at GZIP_STATE: no gzip header on either side *)
  assert (G4 : (ds_status s4 =? GZIP_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, GZIP_STATE in *; clear - K4 N0; lia).
  rewrite G4. cbv beta iota.
  (* the four header-record states are not pending *)
  assert (X1 : (ds_status s4 =? EXTRA_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, EXTRA_STATE in *; clear - K4 N1; lia).
  assert (X2 : (ds_status s4 =? NAME_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, NAME_STATE in *; clear - K4 N2; lia).
  assert (X3 : (ds_status s4 =? COMMENT_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, COMMENT_STATE in *; clear - K4 N3; lia).
  assert (X4 : (ds_status s4 =? HCRC_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, HCRC_STATE in *; clear - K4 N4; lia).
  unfold deflate_extra_state, deflate_name_state, deflate_comment_state, deflate_hcrc_state.
  rewrite X1; cbn [negb]. rewrite X2; cbn [negb]. rewrite X3; cbn [negb]. rewrite X4; cbn [negb].
  reflexivity.
Qed.
