(*         (E1b(2) S6.2,           ): deflate() on a state whose window the driver's 14x guard calls bad
   (DslSpec.ZArmsD.dslp_window_bad), when the guard lets the call through (dslp_deflate_bad = false), returns before
   any compressor.
   - deflate_core_g in phases: deflate_core_g_front (front_spec_g: efl's RefDeflateHdr5.front_spec with the header
     record's states, f3g_spec);
   - the byte accounting of the header states (phi: the room the output has beyond pending and the bit buffer;
     f3g_acc: a header pass that completes had room for every byte it wrote);
   - the guard's soundness: bad_window_refused / guard_no_blocks (no FrontBlocks).
   Single-state premises at entry: acc (counter ranges) and gzp (the header record agrees with the header progress;
   vacuous under srep_def's di_live). Proof style: conversions of big model terms are done on the goal (on_hyp) and
   projections by rewriting (projdb), since the kernel re-checks hypothesis conversions over put_byte chains slowly. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.

(** bi_flush moves [dslp_bit_bytes bi_valid] whole bytes of the bit buffer into pending *)
Lemma bi_flush_counts : forall s, 0 <= ds_bi_valid s <= 16 ->
  ds_pending (bi_flush s) = ds_pending s + dslp_bit_bytes (ds_bi_valid s)
  /\ 0 <= ds_bi_valid (bi_flush s) < 8
  /\ cs_avail_out (ds_strm (bi_flush s)) = cs_avail_out (ds_strm s)
  /\ cs_avail_in (ds_strm (bi_flush s)) = cs_avail_in (ds_strm s)
  /\ ds_status (bi_flush s) = ds_status s /\ ds_lookahead (bi_flush s) = ds_lookahead s.
Proof.
  intros s Hb. unfold bi_flush, dslp_bit_bytes.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E16 | N16].
  - unfold put_short, put_byte. cbn. rewrite E16. cbn. repeat split; lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L8 | L8].
    + unfold put_byte. cbn. destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia |].
      destruct (Z.leb_spec 8 (ds_bi_valid s)); [| lia]. repeat split; lia.
    + destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia |]. destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia |].
      repeat split; lia.
Qed.

(** flush_pending emits [min avail_out (pending + bit bytes)] bytes; the stream's input, the status and the
    lookahead stay *)
Lemma flush_pending_counts : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s ->
  0 <= cs_avail_out (ds_strm s) -> ds_pending s + 2 < 2 ^ 32 ->
  let n := Z.min (cs_avail_out (ds_strm s)) (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) in
  ds_pending (flush_pending s) = ds_pending s + dslp_bit_bytes (ds_bi_valid s) - n
  /\ cs_avail_out (ds_strm (flush_pending s)) = cs_avail_out (ds_strm s) - n
  /\ cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s)
  /\ ds_status (flush_pending s) = ds_status s /\ ds_lookahead (flush_pending s) = ds_lookahead s
  /\ 0 <= ds_bi_valid (flush_pending s) < 8.
Proof.
  intros s Hb Hp Ho Hw n.
  pose proof (bi_flush_counts s Hb) as (P1 & B1 & O1 & I1 & S1 & L1).
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *.
  assert (W : wrap32 (ds_pending t) = ds_pending t)
    by (unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small; lia).
  rewrite W. subst n.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm t)) (ds_pending t)) as [LT | GE].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm t)) 0) as [Z0 | NZ].
    + repeat split; lia.
    + unfold cs_emit. cbn. destruct (Z.eqb_spec (ds_pending t - cs_avail_out (ds_strm t)) 0); cbn; repeat split; lia.
  - destruct (Z.eqb_spec (ds_pending t) 0) as [Z0 | NZ].
    + repeat split; lia.
    + unfold cs_emit. cbn. destruct (Z.eqb_spec (ds_pending t - ds_pending t) 0); [| lia]. cbn. repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** deflate_core_g in phases *)
(* ===================================================================== *)

(** the header states of one call (deflate_core_g between the pending flush and deflate_blocks) *)
(** the COMMENT, NAME and EXTRA states onward (each passes a state it does not own through unchanged) *)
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

(** efl's front_spec with [f3g_spec] for the header *)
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

(** a status none of the header states own passes f3g_spec unchanged *)
Lemma f3g_other : forall gzh s, ds_status s <> INIT_STATE -> ds_status s <> GZIP_STATE -> ds_status s <> EXTRA_STATE ->
  ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE -> f3g_spec gzh s = (s, None).
Proof.
  intros gzh s H1 H2 H3 H4 H5 H6. unfold f3g_spec, from_extra, from_name, from_comment.
  rewrite (proj2 (Z.eqb_neq _ _) H1). cbv beta iota zeta delta [andb].
  rewrite (proj2 (Z.eqb_neq _ _) H1). cbv beta iota zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H2). cbv beta iota zeta.
  rewrite (extra_other gzh s H3), (name_other gzh s H4), (comment_other gzh s H5), (hcrc_other gzh s H6). reflexivity.
Qed.

Local Ltac tail_g flush s2 :=
  unfold blocks_or_idle, core_tail; rewrite (deflate_blocks_eq s2 flush);
  destruct (blocks_cond s2 flush); [destruct (blocks_body s2 flush) as [s3 [rc|]]; reflexivity|];
  unfold Z_NO_FLUSH, Z_FINISH; destruct (Z.eqb_spec flush 0) as [->|NZ]; reflexivity.

(* each step reduces the matches its destruct left on constructors before looking for the next scrutinee; a stage's
   option result is split before any pair, so the two sides' copies of a stage reduce together *)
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
(** ** The header states' byte accounting *)
(* ===================================================================== *)

(** the room the output has beyond what pending and the bit buffer hold *)
Definition phi (s : deflate_state) : Z := cs_avail_out (ds_strm s) - ds_pending s - dslp_bit_bytes (ds_bi_valid s).

(** the ranges the accounting keeps *)
Definition acc (s : deflate_state) : Prop :=
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_pending s <= ds_pending_buf_size s /\ 0 <= cs_avail_out (ds_strm s)
  /\ 16 <= ds_pending_buf_size s /\ ds_pending_buf_size s + 4 < 2 ^ 32.

(** what a header state ends with besides the counts: the input count, the lookahead *)
Definition hk (s : deflate_state) : Z * Z := (cs_avail_in (ds_strm s), ds_lookahead s).

(** put_byte, by projection (rewrite lemmas: unfolding put_byte copies its state) *)
Lemma pb_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1. Proof. intros; reflexivity. Qed.
Lemma pb_strm : forall s c, ds_strm (put_byte s c) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pb_bi : forall s c, ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pb_status : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pb_gzindex : forall s c, ds_gzindex (put_byte s c) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pb_strstart : forall s c, ds_strstart (put_byte s c) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pb_gzhead : forall s c, ds_gzhead (put_byte s c) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pb_wrap : forall s c, ds_wrap (put_byte s c) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pb_look : forall s c, ds_lookahead (put_byte s c) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pb_size : forall s c, ds_pending_buf_size (put_byte s c) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pb_level : forall s c, ds_level (put_byte s c) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pb_strategy : forall s c, ds_strategy (put_byte s c) = ds_strategy s. Proof. intros; reflexivity. Qed.

(** projections through the setters by cbn: only for goals over a plain variable state (the kernel re-checks a cbn step
    as a conversion, and over a put_byte chain that conversion compares whole records: minutes at Qed) *)
Ltac proj_cbn :=
  repeat progress (
    cbn [ds_pending ds_strm ds_bi_valid ds_status ds_gzindex ds_strstart ds_gzhead ds_wrap ds_lookahead
         ds_pending_buf_size ds_level ds_strategy cs_avail_out cs_avail_in
         set_status set_gzindex set_last_flush set_pending set_pending_buf set_strm cset_adler crc_pending copy_extra];
    rewrite ?pb_pending, ?pb_strm, ?pb_bi, ?pb_status, ?pb_gzindex, ?pb_strstart, ?pb_gzhead, ?pb_wrap, ?pb_look,
      ?pb_size, ?pb_level, ?pb_strategy).

(** projections through the setters and header helpers, as rewrite lemmas (projdb) *)
Lemma pj_pending_status : forall s v, ds_pending (set_status s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_status : forall s v, ds_strm (set_status s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_status : forall s v, ds_bi_valid (set_status s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_status : forall s v, ds_status (set_status s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_status : forall s v, ds_gzindex (set_status s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_status : forall s v, ds_strstart (set_status s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_status : forall s v, ds_gzhead (set_status s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_status : forall s v, ds_wrap (set_status s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_status : forall s v, ds_lookahead (set_status s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_status : forall s v, ds_pending_buf_size (set_status s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_status : forall s v, ds_level (set_status s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_status : forall s v, ds_strategy (set_status s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_gzindex : forall s v, ds_pending (set_gzindex s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_gzindex : forall s v, ds_strm (set_gzindex s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_gzindex : forall s v, ds_bi_valid (set_gzindex s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_gzindex : forall s v, ds_status (set_gzindex s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_gzindex : forall s v, ds_gzindex (set_gzindex s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_gzindex : forall s v, ds_strstart (set_gzindex s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_gzindex : forall s v, ds_gzhead (set_gzindex s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_gzindex : forall s v, ds_wrap (set_gzindex s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_gzindex : forall s v, ds_lookahead (set_gzindex s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_gzindex : forall s v, ds_pending_buf_size (set_gzindex s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_gzindex : forall s v, ds_level (set_gzindex s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_gzindex : forall s v, ds_strategy (set_gzindex s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_last_flush : forall s v, ds_pending (set_last_flush s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_last_flush : forall s v, ds_strm (set_last_flush s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_last_flush : forall s v, ds_bi_valid (set_last_flush s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_last_flush : forall s v, ds_status (set_last_flush s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_last_flush : forall s v, ds_gzindex (set_last_flush s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_last_flush : forall s v, ds_strstart (set_last_flush s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_last_flush : forall s v, ds_gzhead (set_last_flush s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_last_flush : forall s v, ds_wrap (set_last_flush s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_last_flush : forall s v, ds_lookahead (set_last_flush s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_last_flush : forall s v, ds_pending_buf_size (set_last_flush s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_last_flush : forall s v, ds_level (set_last_flush s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_last_flush : forall s v, ds_strategy (set_last_flush s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_pending : forall s v, ds_pending (set_pending s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_strm_pending : forall s v, ds_strm (set_pending s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_pending : forall s v, ds_bi_valid (set_pending s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_pending : forall s v, ds_status (set_pending s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_pending : forall s v, ds_gzindex (set_pending s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_pending : forall s v, ds_strstart (set_pending s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_pending : forall s v, ds_gzhead (set_pending s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_pending : forall s v, ds_wrap (set_pending s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_pending : forall s v, ds_lookahead (set_pending s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_pending : forall s v, ds_pending_buf_size (set_pending s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_pending : forall s v, ds_level (set_pending s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_pending : forall s v, ds_strategy (set_pending s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_pending_buf : forall s v, ds_pending (set_pending_buf s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_pending_buf : forall s v, ds_strm (set_pending_buf s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_pending_buf : forall s v, ds_bi_valid (set_pending_buf s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_pending_buf : forall s v, ds_status (set_pending_buf s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_pending_buf : forall s v, ds_gzindex (set_pending_buf s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_pending_buf : forall s v, ds_strstart (set_pending_buf s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_pending_buf : forall s v, ds_gzhead (set_pending_buf s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_pending_buf : forall s v, ds_wrap (set_pending_buf s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_pending_buf : forall s v, ds_lookahead (set_pending_buf s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_pending_buf : forall s v, ds_pending_buf_size (set_pending_buf s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_pending_buf : forall s v, ds_level (set_pending_buf s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_pending_buf : forall s v, ds_strategy (set_pending_buf s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_strm : forall s v, ds_pending (set_strm s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_strm : forall s v, ds_strm (set_strm s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_strm : forall s v, ds_bi_valid (set_strm s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_strm : forall s v, ds_status (set_strm s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_strm : forall s v, ds_gzindex (set_strm s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_strm : forall s v, ds_strstart (set_strm s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_strm : forall s v, ds_gzhead (set_strm s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_strm : forall s v, ds_wrap (set_strm s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_strm : forall s v, ds_lookahead (set_strm s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_strm : forall s v, ds_pending_buf_size (set_strm s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_strm : forall s v, ds_level (set_strm s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_strm : forall s v, ds_strategy (set_strm s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_copy_extra : forall gzh s k, ds_pending (copy_extra gzh s k) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_crc_pending : forall s b, ds_pending (crc_pending s b) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_copy_extra : forall gzh s k, ds_strm (copy_extra gzh s k) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_copy_extra : forall gzh s k, ds_bi_valid (copy_extra gzh s k) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_crc_pending : forall s b, ds_bi_valid (crc_pending s b) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_copy_extra : forall gzh s k, ds_status (copy_extra gzh s k) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_status_crc_pending : forall s b, ds_status (crc_pending s b) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_copy_extra : forall gzh s k, ds_gzindex (copy_extra gzh s k) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_crc_pending : forall s b, ds_gzindex (crc_pending s b) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_copy_extra : forall gzh s k, ds_strstart (copy_extra gzh s k) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_crc_pending : forall s b, ds_strstart (crc_pending s b) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_copy_extra : forall gzh s k, ds_gzhead (copy_extra gzh s k) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_crc_pending : forall s b, ds_gzhead (crc_pending s b) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_copy_extra : forall gzh s k, ds_wrap (copy_extra gzh s k) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_crc_pending : forall s b, ds_wrap (crc_pending s b) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_copy_extra : forall gzh s k, ds_lookahead (copy_extra gzh s k) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_crc_pending : forall s b, ds_lookahead (crc_pending s b) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_copy_extra : forall gzh s k, ds_pending_buf_size (copy_extra gzh s k) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_crc_pending : forall s b, ds_pending_buf_size (crc_pending s b) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_copy_extra : forall gzh s k, ds_level (copy_extra gzh s k) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_level_crc_pending : forall s b, ds_level (crc_pending s b) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_copy_extra : forall gzh s k, ds_strategy (copy_extra gzh s k) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_crc_pending : forall s b, ds_strategy (crc_pending s b) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_avail_out_cset_adler : forall st a, cs_avail_out (cset_adler st a) = cs_avail_out st. Proof. intros; reflexivity. Qed.
Lemma pj_avail_out_crc_pending : forall s b, cs_avail_out (ds_strm (crc_pending s b)) = cs_avail_out (ds_strm s). Proof. intros; reflexivity. Qed.
Lemma pj_avail_in_cset_adler : forall st a, cs_avail_in (cset_adler st a) = cs_avail_in st. Proof. intros; reflexivity. Qed.
Lemma pj_avail_in_crc_pending : forall s b, cs_avail_in (ds_strm (crc_pending s b)) = cs_avail_in (ds_strm s). Proof. intros; reflexivity. Qed.
Create HintDb projdb.
#[local] Hint Rewrite pj_pending_status pj_strm_status pj_bi_valid_status pj_status_status pj_gzindex_status pj_strstart_status pj_gzhead_status pj_wrap_status pj_lookahead_status pj_pending_buf_size_status pj_level_status pj_strategy_status pj_pending_gzindex pj_strm_gzindex pj_bi_valid_gzindex pj_status_gzindex pj_gzindex_gzindex pj_strstart_gzindex pj_gzhead_gzindex pj_wrap_gzindex pj_lookahead_gzindex pj_pending_buf_size_gzindex pj_level_gzindex pj_strategy_gzindex pj_pending_last_flush pj_strm_last_flush pj_bi_valid_last_flush pj_status_last_flush pj_gzindex_last_flush pj_strstart_last_flush pj_gzhead_last_flush pj_wrap_last_flush pj_lookahead_last_flush pj_pending_buf_size_last_flush pj_level_last_flush pj_strategy_last_flush pj_pending_pending pj_strm_pending pj_bi_valid_pending pj_status_pending pj_gzindex_pending pj_strstart_pending pj_gzhead_pending pj_wrap_pending pj_lookahead_pending pj_pending_buf_size_pending pj_level_pending pj_strategy_pending pj_pending_pending_buf pj_strm_pending_buf pj_bi_valid_pending_buf pj_status_pending_buf pj_gzindex_pending_buf pj_strstart_pending_buf pj_gzhead_pending_buf pj_wrap_pending_buf pj_lookahead_pending_buf pj_pending_buf_size_pending_buf pj_level_pending_buf pj_strategy_pending_buf pj_pending_strm pj_strm_strm pj_bi_valid_strm pj_status_strm pj_gzindex_strm pj_strstart_strm pj_gzhead_strm pj_wrap_strm pj_lookahead_strm pj_pending_buf_size_strm pj_level_strm pj_strategy_strm pj_pending_copy_extra pj_pending_crc_pending pj_strm_copy_extra pj_bi_valid_copy_extra pj_bi_valid_crc_pending pj_status_copy_extra pj_status_crc_pending pj_gzindex_copy_extra pj_gzindex_crc_pending pj_strstart_copy_extra pj_strstart_crc_pending pj_gzhead_copy_extra pj_gzhead_crc_pending pj_wrap_copy_extra pj_wrap_crc_pending pj_lookahead_copy_extra pj_lookahead_crc_pending pj_pending_buf_size_copy_extra pj_pending_buf_size_crc_pending pj_level_copy_extra pj_level_crc_pending pj_strategy_copy_extra pj_strategy_crc_pending pj_avail_out_cset_adler pj_avail_out_crc_pending pj_avail_in_cset_adler pj_avail_in_crc_pending pb_pending pb_strm pb_bi pb_status pb_gzindex pb_strstart pb_gzhead pb_wrap pb_look pb_size pb_level pb_strategy : projdb.

(** projections by rewriting only: what the kernel re-checks is a chain of eq_ind steps *)
Ltac proj_simp := autorewrite with projdb.
(*           (G09 speed,     ): the bytes a put_byte chain stores never reach the projections projdb rewrites (pending,
   status, strm, ...): abstract them first (a stronger goal), so autorewrite walks a much smaller term *)
Ltac pb_gen :=
  repeat match goal with |- context [put_byte _ ?c] =>
    lazymatch c with ?f _ => generalize c; let b := fresh "b" in intros b end end.

Lemma hcrc_update_proj : forall gzh s beg,
  ds_pending (hcrc_update gzh s beg) = ds_pending s /\ cs_avail_out (ds_strm (hcrc_update gzh s beg)) = cs_avail_out (ds_strm s)
  /\ cs_avail_in (ds_strm (hcrc_update gzh s beg)) = cs_avail_in (ds_strm s) /\ ds_bi_valid (hcrc_update gzh s beg) = ds_bi_valid s
  /\ ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s
  /\ ds_lookahead (hcrc_update gzh s beg) = ds_lookahead s
  /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s.
Proof. intros gzh s beg. unfold hcrc_update. destruct (_ && _); proj_cbn; repeat split; reflexivity. Qed.

Ltac hcrc_simp :=
  repeat match goal with
  | |- context [hcrc_update ?g ?t ?b] =>
      let H := fresh in pose proof (hcrc_update_proj g t b) as H;
      destruct H as (?Hp & ?Ho & ?Hi & ?Hb & ?Hs & ?Hg & ?Hl & ?Hz);
      rewrite ?Hp, ?Ho, ?Hi, ?Hb, ?Hs, ?Hg, ?Hl, ?Hz; clear Hp Ho Hi Hb Hs Hg Hl Hz
  end.

Lemma bb_small : forall b, b < 8 -> dslp_bit_bytes b = 0.
Proof. intros b H. unfold dslp_bit_bytes. destruct (Z.leb_spec 16 b); [lia|]. destruct (Z.leb_spec 8 b); [lia|]. reflexivity. Qed.

Lemma bf_keep : forall s, ds_gzindex (bi_flush s) = ds_gzindex s /\ ds_pending_buf_size (bi_flush s) = ds_pending_buf_size s
  /\ ds_strstart (bi_flush s) = ds_strstart s /\ ds_gzhead (bi_flush s) = ds_gzhead s /\ ds_wrap (bi_flush s) = ds_wrap s.
Proof.
  intros s. unfold bi_flush, put_short. destruct (_ =? 16); [|destruct (8 <=? _)]; cbv zeta; proj_cbn; repeat split; reflexivity.
Qed.

Lemma fp_keep : forall s, ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ ds_strstart (flush_pending s) = ds_strstart s /\ ds_gzhead (flush_pending s) = ds_gzhead s /\ ds_wrap (flush_pending s) = ds_wrap s.
Proof.
  intros s. pose proof (bf_keep s) as (G & Z1 & T & H & W).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *. clearbody t. cbv zeta.
  destruct (_ =? 0); [repeat split; assumption|].
  destruct (_ =? 0); proj_cbn; repeat split; assumption.
Qed.

(** flush_pending keeps phi; when it drains, phi was the room the output had left *)
Lemma fp_acc : forall s, acc s ->
  phi (flush_pending s) = phi s /\ hk (flush_pending s) = hk s /\ ds_status (flush_pending s) = ds_status s
  /\ ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ (ds_pending (flush_pending s) = 0 -> acc (flush_pending s) /\ 0 <= phi s).
Proof.
  intros s A. destruct A as (Ab & Ap & Ao & As & Aw).
  pose proof (flush_pending_counts s Ab ltac:(lia) Ao ltac:(lia)) as (P & O & I & S & L & B). cbv zeta in P, O.
  pose proof (fp_keep s) as (G & Z1 & _ & _ & _).
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  assert (B0 : dslp_bit_bytes (ds_bi_valid (flush_pending s)) = 0) by (apply bb_small; lia).
  unfold phi, hk. rewrite P, O, I, L, S, G, Z1, B0.
  split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros P0. split; [unfold acc; rewrite O, Z1; lia | lia].
Qed.

(** the final [flush_pending; if (s->pending != 0) return Z_OK] of a header state *)
Lemma fin_acc : forall s t, acc s ->
  (if negb (ds_pending (flush_pending s) =? 0) then (set_last_flush (flush_pending s) (-1), Some Z_OK)
   else (flush_pending s, None)) = (t, None) ->
  acc t /\ 0 <= phi s /\ phi t = phi s /\ hk t = hk s /\ ds_status t = ds_status s /\ ds_pending t = 0.
Proof.
  intros s t A E. pose proof (fp_acc s A) as (Ph & H & S & _ & _ & D).
  destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [P0 | P0]; cbn in E; [| discriminate].
  injection E as <-. destruct (D P0) as [A' F]. tauto.
Qed.

(** *** the NAME / COMMENT loop *)

Lemma zstrlen_nth : forall (str : list Z) n,
  (nth n str 0 = 0 -> zstrlen (skipn n str) = O)
  /\ (nth n str 0 <> 0 -> zstrlen (skipn n str) = S (zstrlen (skipn (S n) str))).
Proof.
  induction str as [|c r IH]; intros n.
  - split; intros H; destruct n; cbn in *; try reflexivity; contradiction.
  - destruct n as [|m].
    + cbn. split; intros H.
      * rewrite H. reflexivity.
      * destruct (Z.eqb_spec c 0); [contradiction | reflexivity].
    + cbn. apply IH.
Qed.

(** one trip's room check: a full buffer is flushed, and a flush that cannot drain stops the loop *)
Definition str_room (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state * Z * bool :=
  if ds_pending s =? ds_pending_buf_size s then
    let x := flush_pending (hcrc_update gzh s beg) in
    if negb (ds_pending x =? 0) then (set_last_flush x (-1), beg, true) else (x, 0, false)
  else (s, beg, false).

Lemma str_loop_S : forall f gzh str s beg, str_loop (S f) gzh str s beg =
  let '(s1, beg1, stop) := str_room gzh s beg in
  if stop then inr s1
  else
    let val := buf_get str (ds_gzindex s1) in
    let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
    if val =? 0 then inl (s2, beg1) else str_loop f gzh str s2 beg1.
Proof. reflexivity. Qed.

Lemma hcrc_acc : forall gzh s beg, acc s -> acc (hcrc_update gzh s beg) /\ phi (hcrc_update gzh s beg) = phi s
  /\ hk (hcrc_update gzh s beg) = hk s.
Proof. intros gzh s beg A. unfold acc, phi, hk in *. hcrc_simp. tauto. Qed.

Lemma str_room_acc : forall gzh s beg s1 beg1, acc s -> str_room gzh s beg = (s1, beg1, false) ->
  acc s1 /\ ds_pending s1 < ds_pending_buf_size s1 /\ phi s1 = phi s /\ hk s1 = hk s /\ ds_status s1 = ds_status s
  /\ ds_gzindex s1 = ds_gzindex s.
Proof.
  intros gzh s beg s1 beg1 A E. unfold str_room in E.
  destruct (Z.eqb_spec (ds_pending s) (ds_pending_buf_size s)) as [Q | Q].
  - cbv zeta in E. pose proof (hcrc_acc gzh s beg A) as (A1 & Ph1 & H1).
    pose proof (hcrc_update_proj gzh s beg) as (_ & _ & _ & _ & S1 & G1 & _ & Z1).
    pose proof (fp_acc _ A1) as (Ph & H & S & G & Z2 & D).
    destruct (Z.eqb_spec (ds_pending (flush_pending (hcrc_update gzh s beg))) 0) as [P0 | P0];
      cbv beta iota delta [negb] in E; [| discriminate].
    injection E as <- <-. destruct (D P0) as [A2 _]. rewrite P0, Z2, Z1.
    destruct A as (_ & _ & _ & As & _). split; [assumption|]. repeat split; try assumption; try lia; congruence.
  - injection E as <- <-. destruct A as (Ab & Ap & Ao & As & Aw). repeat split; try lia.
Qed.

Lemma str_loop_acc : forall f gzh str s beg s2 beg2, acc s -> 0 <= ds_gzindex s ->
  (zstrlen (skipn (Z.to_nat (ds_gzindex s)) str) < f)%nat ->
  str_loop f gzh str s beg = inl (s2, beg2) ->
  acc s2 /\ phi s2 = phi s - (Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) str)) + 1)
  /\ hk s2 = hk s /\ ds_status s2 = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh str s beg s2 beg2 A G0 F E; [lia|].
  rewrite str_loop_S in E.
  destruct (str_room gzh s beg) as [[s1 beg1] stop] eqn:R. destruct stop; [discriminate|].
  destruct (str_room_acc gzh s beg s1 beg1 A R) as (A1 & L1 & Ph1 & H1 & S1 & G1).
  cbv zeta in E.
  set (i := ds_gzindex s1) in *. set (val := buf_get str i) in *.
  set (s3 := put_byte (set_gzindex s1 (i + 1)) val) in *.
  assert (A3 : acc s3) by (unfold acc, s3 in *; proj_simp; lia).
  assert (Ph3 : phi s3 = phi s1 - 1) by (unfold phi, s3; proj_simp; lia).
  assert (H3 : hk s3 = hk s1) by (unfold hk, s3; proj_simp; reflexivity).
  assert (S3 : ds_status s3 = ds_status s1) by (unfold s3; proj_simp; reflexivity).
  assert (G3 : ds_gzindex s3 = i + 1) by (unfold s3; proj_simp; reflexivity).
  pose proof (zstrlen_nth str (Z.to_nat i)) as [Z0 ZS].
  assert (VN : val = nth (Z.to_nat i) str 0) by reflexivity.
  rewrite <- G1 in F, G0 |- *.
  destruct (Z.eqb_spec val 0) as [V0 | V0].
  - injection E as <- <-. rewrite (Z0 ltac:(congruence)). cbn [Z.of_nat]. split; [assumption|]. repeat split; try assumption; try lia; congruence.
  - assert (Zs : zstrlen (skipn (Z.to_nat i) str) = S (zstrlen (skipn (S (Z.to_nat i)) str))) by (apply ZS; congruence).
    assert (Ti : Z.to_nat (ds_gzindex s3) = S (Z.to_nat i)) by (rewrite G3; rewrite Z2Nat.inj_add by lia; cbn; lia).
    rewrite Zs in F |- *.
    destruct (IH gzh str s3 beg1 s2 beg2 A3 ltac:(lia) ltac:(rewrite Ti; lia) E) as (A2 & Ph2 & H2 & S2).
    rewrite Ti in Ph2. rewrite Nat2Z.inj_succ. split; [assumption|]. repeat split; try assumption; try lia; congruence.
Qed.

(** *** the EXTRA loop *)

Definition ex_fill (gzh : gz_header) (s : deflate_state) (beg copy : Z) : deflate_state :=
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Lemma extra_loop_S : forall f gzh s beg lft, extra_loop (S f) gzh s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
    let x := flush_pending (ex_fill gzh s beg copy) in
    if negb (ds_pending x =? 0) then inr (set_last_flush x (-1)) else extra_loop f gzh x 0 (wrap32 (lft - copy))
  else inl (s, beg, lft).
Proof. reflexivity. Qed.

Lemma wrap32_id : forall z, 0 <= z < 2 ^ 32 -> wrap32 z = z.
Proof. intros z H. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma ex_fill_acc : forall gzh s beg, acc s ->
  let copy := ds_pending_buf_size s - ds_pending s in
  acc (ex_fill gzh s beg copy) /\ ds_pending (ex_fill gzh s beg copy) = ds_pending_buf_size s
  /\ phi (ex_fill gzh s beg copy) = phi s - copy /\ hk (ex_fill gzh s beg copy) = hk s
  /\ ds_status (ex_fill gzh s beg copy) = ds_status s /\ ds_pending_buf_size (ex_fill gzh s beg copy) = ds_pending_buf_size s.
Proof.
  intros gzh s beg A. cbv zeta. unfold ex_fill. cbv zeta.
  set (c := ds_pending_buf_size s - ds_pending s).
  set (t := set_pending (copy_extra gzh s c) (ds_pending_buf_size (copy_extra gzh s c))).
  assert (T : ds_pending t = ds_pending_buf_size s /\ cs_avail_out (ds_strm t) = cs_avail_out (ds_strm s)
              /\ cs_avail_in (ds_strm t) = cs_avail_in (ds_strm s) /\ ds_bi_valid t = ds_bi_valid s
              /\ ds_status t = ds_status s /\ ds_lookahead t = ds_lookahead s
              /\ ds_pending_buf_size t = ds_pending_buf_size s) by (unfold t; proj_simp; repeat split; reflexivity).
  pose proof (hcrc_update_proj gzh t beg) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
  clearbody t. destruct T as (Tp & To & Ti & Tb & Ts & Tl & Tz).
  unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hs, Hl, Hz, Tp, To, Ti, Tb, Ts, Tl, Tz.
  unfold acc in A. unfold c. split; [lia|]. repeat split; try lia; reflexivity.
Qed.

Lemma extra_loop_acc : forall f gzh s beg lft s1 beg1 lft1, acc s -> 0 <= lft < 2 ^ 32 ->
  ds_pending s + lft < ds_pending_buf_size s + Z.of_nat f * ds_pending_buf_size s ->
  extra_loop f gzh s beg lft = inl (s1, beg1, lft1) ->
  acc s1 /\ phi s1 - lft1 = phi s - lft /\ 0 <= lft1 /\ ds_pending s1 + lft1 <= ds_pending_buf_size s1
  /\ hk s1 = hk s /\ ds_status s1 = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft s1 beg1 lft1 A L Q E.
  - cbn in E. injection E as <- <- <-. cbn [Z.of_nat] in Q. destruct A as (Ab & Ap & Ao & As & Aw).
    repeat split; try lia.
  - rewrite extra_loop_S in E.
    destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [LT | GE]; cbv zeta in E.
    + pose proof A as (Ab & Ap & Ao & As & Aw).
      rewrite (wrap32_id (ds_pending_buf_size s - ds_pending s)) in E by lia.
      rewrite (wrap32_id (lft - (ds_pending_buf_size s - ds_pending s))) in E by lia.
      destruct (ex_fill_acc gzh s beg A) as (Af & Pf & Phf & Hf & Sf & Zf). cbv zeta in Af, Pf, Phf, Hf, Sf, Zf.
      set (x0 := ex_fill gzh s beg (ds_pending_buf_size s - ds_pending s)) in *.
      pose proof (fp_acc x0 Af) as (Ph & H & S & _ & Z2 & D).
      destruct (Z.eqb_spec (ds_pending (flush_pending x0)) 0) as [P0 | P0]; cbv beta iota delta [negb] in E; [| discriminate].
      destruct (D P0) as [A2 _].
      rewrite Nat2Z.inj_succ in Q.
      destruct (IH gzh (flush_pending x0) 0 (lft - (ds_pending_buf_size s - ds_pending s)) s1 beg1 lft1 A2 ltac:(lia) ltac:(rewrite P0, Z2, Zf; nia) E)
        as (A1 & Ph1 & L1 & Q1 & H1 & S1).
      split; [assumption|]. repeat split; try assumption; try lia; congruence.
    + injection E as <- <- <-. destruct A as (Ab & Ap & Ao & As & Aw). repeat split; try lia.
Qed.

(** *** the header states, one by one *)

(** convert hypothesis E by converting the goal it is reverted into: a conversion [... in E] on a big model term,
    followed by a use of E, cost minutes of kernel time at Qed (the kernel re-checks E's old type against the new one
    the slow way round); the same conversion on the goal checks in milliseconds *)
Ltac on_hyp E tac := revert E; tac; intros E.

(** a header state's last [flush_pending; if (s->pending != 0) return] in E, on the state [X] it flushes *)
Ltac fin_step E t :=
  lazymatch type of E with
  | context [flush_pending ?X] =>
      let AX := fresh "AX" in
      assert (AX : acc X) by (unfold acc in *; pb_gen; proj_simp; lia);
      let F := fresh "F" in
      pose proof (fin_acc X t AX E) as F; clear E;
      destruct F as (?At & ?Pf & _ & ?Ht & ?St & ?Pz);
      revert Pf Ht St; unfold phi, hk; pb_gen; proj_simp; intros Pf Ht St
  end.

Lemma zlib_acc : forall s t, acc s -> ds_pending s = 0 -> deflate_zlib_header s = (t, None) ->
  acc t /\ 0 <= phi s - (2 + (if ds_strstart s =? 0 then 0 else 4)) /\ hk t = hk s /\ ds_status t = BUSY_STATE
  /\ ds_pending t = 0.
Proof.
  intros s t A P0 E. on_hyp E ltac:(unfold deflate_zlib_header, putShortMSB; cbv zeta; rewrite !pb_strstart).
  (*           (G09 speed,     ): one sentence per goal (1.47 s u as one at load 114) *)
  destruct (Z.eqb_spec (ds_strstart s) 0) as [S0 | S0].
  - on_hyp E ltac:(cbn [negb]).
    fin_step E t; unfold phi, hk; refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; lia.
  - on_hyp E ltac:(cbn [negb]).
    fin_step E t; unfold phi, hk; refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; lia.
Qed.

Lemma gzip0_acc : forall s t, acc s -> ds_pending s = 0 -> deflate_gzip_header s = (t, None) ->
  acc t /\ 0 <= phi s - 10 /\ hk t = hk s /\ ds_status t = BUSY_STATE /\ ds_pending t = 0.
Proof.
  intros s t A P0 E. on_hyp E ltac:(unfold deflate_gzip_header; cbv zeta).
  fin_step E t; unfold phi, hk; refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; lia.
Qed.

(*           (G09 speed,     ): pb_gen for gzipg_acc's chain, wider. The level byte is an `if` over the 8-byte state
   (three copies of the chain, which `?f _` does not match), so every stored byte that is not a literal or a variable
   is abstracted; and so is the adler value set_strm stores. acc / phi / hk, status and gzindex read neither, so the
   goal stays provable and projdb walks a much smaller term (proj_simp 1.8 s u at load 123) *)
Local Ltac gz_gen :=
  repeat match goal with
  | |- context [put_byte _ ?c] =>
      lazymatch c with
      | Zpos _ => fail | Zneg _ => fail | Z0 => fail
      | _ => tryif is_var c then fail else (generalize c; let b := fresh "b" in intros b)
      end
  | |- context [cset_adler _ ?v] =>
      tryif is_var v then fail else (generalize v; let a := fresh "a" in intros a)
  end.

Lemma gzipg_acc : forall gzh s t, acc s -> ds_pending s = 0 -> ds_gzhead s <> 0 -> deflate_gzip_header_g gzh s = (t, None) ->
  acc t /\ phi t = phi s - (10 + match gzh_extra gzh with Some _ => 2 | None => 0 end) /\ hk t = hk s
  /\ ds_status t = EXTRA_STATE /\ ds_gzindex t = 0.
Proof.
  intros gzh s t A P0 G E.
  on_hyp E ltac:(unfold deflate_gzip_header_g; rewrite (proj2 (Z.eqb_neq _ _) G); cbv beta iota zeta).
  injection E as <-.
  (*           (G09 speed,     ): the four header shapes as four bullets (6.3 s u as one sentence); the stored values
     abstracted by gz_gen first *)
  destruct (gzh_extra gzh); destruct (negb (gzh_hcrc gzh =? 0)).
  - unfold acc, phi, hk in *; gz_gen.
    proj_simp.
    (split; [lia|]); (split; [lia|]); repeat split; reflexivity.
  - unfold acc, phi, hk in *; gz_gen.
    proj_simp.
    (split; [lia|]); (split; [lia|]); repeat split; reflexivity.
  - unfold acc, phi, hk in *; gz_gen.
    proj_simp.
    (split; [lia|]); (split; [lia|]); repeat split; reflexivity.
  - unfold acc, phi, hk in *; gz_gen.
    proj_simp.
    (split; [lia|]); (split; [lia|]); repeat split; reflexivity.
Qed.

Lemma land16 : forall x, 0 <= Z.land x 65535 < 65536.
Proof. intros x. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma extra_acc : forall gzh s t, acc s -> ds_status s = EXTRA_STATE -> 0 <= ds_gzindex s ->
  (gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535) ->
  deflate_extra_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_extra gzh with Some _ => Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s | None => 0 end
  /\ hk t = hk s /\ ds_status t = NAME_STATE
  /\ ds_gzindex t = match gzh_extra gzh with Some _ => 0 | None => ds_gzindex s end.
Proof.
  intros gzh s t A Hst G0 GL E. on_hyp E ltac:(unfold deflate_extra_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_extra gzh) as [l|] eqn:EX.
  - specialize (GL ltac:(discriminate)). pose proof (land16 (gzh_extra_len gzh)) as L16.
    rewrite (wrap32_id (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) in E by lia.
    set (lft := Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s) in *.
    destruct (extra_loop (S (S (Z.to_nat lft))) gzh s (ds_pending s) lft) as [[[s1 beg1] lft1] | s1] eqn:EL; [| discriminate].
    pose proof A as (Ab & Ap & Ao & As & Aw).
    destruct (extra_loop_acc (S (S (Z.to_nat lft))) gzh s (ds_pending s) lft s1 beg1 lft1 A ltac:(lia)
                ltac:(rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; nia) EL) as (A1 & Ph1 & L1 & Q1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    set (u := set_pending (copy_extra gzh s1 lft1) _).
    assert (T : ds_pending u = ds_pending s1 + lft1 /\ cs_avail_out (ds_strm u) = cs_avail_out (ds_strm s1)
                /\ cs_avail_in (ds_strm u) = cs_avail_in (ds_strm s1) /\ ds_bi_valid u = ds_bi_valid s1
                /\ ds_status u = ds_status s1 /\ ds_lookahead u = ds_lookahead s1
                /\ ds_pending_buf_size u = ds_pending_buf_size s1) by (unfold u; proj_simp; repeat split; reflexivity).
    pose proof (hcrc_update_proj gzh u beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    clearbody u. destruct T as (Tp & To & Ti & Tb & Ts & Tl & Tz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz, Tp, To, Ti, Tb, Tl, Tz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - on_hyp E ltac:(cbv zeta). injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma zstrlen_cons : forall c r, zstrlen (c :: r) = if c =? 0 then O else S (zstrlen r).
Proof. reflexivity. Qed.

Lemma zstrlen_skipn_le : forall (l : list Z) n, (zstrlen (skipn n l) <= length l)%nat.
Proof.
  induction l as [|c r IH]; intros n.
  - destruct n; cbn; lia.
  - destruct n as [|m]; cbn [skipn length].
    + rewrite zstrlen_cons. destruct (c =? 0); [lia|]. pose proof (IH O) as H. change (skipn 0 r) with r in H. lia.
    + pose proof (IH m) as H. lia.
Qed.

Lemma name_acc : forall gzh s t, acc s -> ds_status s = NAME_STATE -> 0 <= ds_gzindex s ->
  deflate_name_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_name gzh with
                           | Some l => Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) l)) + 1 | None => 0 end
  /\ hk t = hk s /\ ds_status t = COMMENT_STATE
  /\ ds_gzindex t = match gzh_name gzh with Some _ => 0 | None => ds_gzindex s end.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold deflate_name_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_name gzh) as [l|] eqn:EN.
  - on_hyp E ltac:(cbn [gz_str]).
    destruct (str_loop (S (length l)) gzh l s (ds_pending s)) as [[s1 beg1] | s1] eqn:EL; [| discriminate].
    destruct (str_loop_acc (S (length l)) gzh l s (ds_pending s) s1 beg1 A G0 ltac:(pose proof (zstrlen_skipn_le l (Z.to_nat (ds_gzindex s))); lia) EL)
      as (A1 & Ph1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    pose proof (hcrc_update_proj gzh s1 beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma comment_acc : forall gzh s t, acc s -> ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s ->
  deflate_comment_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_comment gzh with
                           | Some l => Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) l)) + 1 | None => 0 end
  /\ hk t = hk s /\ ds_status t = HCRC_STATE.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold deflate_comment_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_comment gzh) as [l|] eqn:EN.
  - on_hyp E ltac:(cbn [gz_str]).
    destruct (str_loop (S (length l)) gzh l s (ds_pending s)) as [[s1 beg1] | s1] eqn:EL; [| discriminate].
    destruct (str_loop_acc (S (length l)) gzh l s (ds_pending s) s1 beg1 A G0 ltac:(pose proof (zstrlen_skipn_le l (Z.to_nat (ds_gzindex s))); lia) EL)
      as (A1 & Ph1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    pose proof (hcrc_update_proj gzh s1 beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma hcrcst_acc : forall gzh s t, acc s -> ds_status s = HCRC_STATE -> deflate_hcrc_state gzh s = (t, None) ->
  acc t /\ 0 <= phi s - (if gzh_hcrc gzh =? 0 then 0 else 2) /\ hk t = hk s /\ ds_status t = BUSY_STATE
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst E. on_hyp E ltac:(unfold deflate_hcrc_state, need_room; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0 | H0]; on_hyp E ltac:(cbn [negb]).
  - on_hyp E ltac:(cbv zeta). fin_step E t. unfold phi, hk.
    refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; lia.
  - pose proof A as (Ab & Ap & Ao & As & Aw).
    destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT | GE]; on_hyp E ltac:(cbv beta iota zeta).
    + pose proof (fp_acc s A) as (Ph & H & S1 & _ & Z2 & D).
      destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [P0 | P0]; on_hyp E ltac:(cbn [negb]); [| discriminate].
      destruct (D P0) as [A2 F0]. set (x := flush_pending s) in *. clearbody x.
      revert Ph H S1 Z2 A2. unfold acc, phi, hk. intros Ph H S1 Z2 A2.
      fin_step E t. unfold phi, hk. refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; try lia; congruence.
    + fin_step E t. unfold phi, hk. refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; try lia; congruence.
Qed.

(** *** the header states of one call, chained *)

(** the bytes each state still writes: the extra field from index [i], a string's rest from [i] and its NUL, the CRC *)
Definition d_extra (gzh : gz_header) (i : Z) : Z :=
  match gzh_extra gzh with Some _ => Z.land (gzh_extra_len gzh) 65535 - i | None => 0 end.
Definition d_str (o : option (list Z)) (i : Z) : Z :=
  match o with Some l => Z.of_nat (zstrlen (skipn (Z.to_nat i) l)) + 1 | None => 0 end.
Definition d_hcrc (gzh : gz_header) : Z := if gzh_hcrc gzh =? 0 then 0 else 2.

Local Ltac sne := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *; lia.

Lemma comment_chain : forall gzh s t, acc s -> ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s ->
  from_comment gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE /\ d_str (gzh_comment gzh) (ds_gzindex s) + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold from_comment).
  destruct (deflate_comment_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (comment_acc gzh s s1 A Hst G0 E1) as (A1 & Ph1 & H1 & S1).
  destruct (hcrcst_acc gzh s1 t A1 S1 E) as (_ & R & H2 & S2 & P2).
  unfold d_str, d_hcrc. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma name_chain : forall gzh s t, acc s -> ds_status s = NAME_STATE -> 0 <= ds_gzindex s ->
  (gzh_name gzh = None -> ds_gzindex s = 0) -> from_name gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ d_str (gzh_name gzh) (ds_gzindex s) + d_str (gzh_comment gzh) 0 + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 GN E. on_hyp E ltac:(unfold from_name).
  destruct (deflate_name_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (name_acc gzh s s1 A Hst G0 E1) as (A1 & Ph1 & H1 & S1 & G1).
  assert (G1' : ds_gzindex s1 = 0) by (rewrite G1; destruct (gzh_name gzh); [reflexivity | apply GN; reflexivity]).
  destruct (comment_chain gzh s1 t A1 S1 ltac:(lia) E) as (H2 & S2 & R & P2).
  rewrite G1' in R. unfold d_str in *. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma extra_chain : forall gzh s t, acc s -> ds_status s = EXTRA_STATE -> 0 <= ds_gzindex s ->
  (gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535) ->
  (gzh_extra gzh = None -> ds_gzindex s = 0) -> from_extra gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ d_extra gzh (ds_gzindex s) + d_str (gzh_name gzh) 0 + d_str (gzh_comment gzh) 0 + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 GL GE E. on_hyp E ltac:(unfold from_extra).
  destruct (deflate_extra_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (extra_acc gzh s s1 A Hst G0 GL E1) as (A1 & Ph1 & H1 & S1 & G1).
  assert (G1' : ds_gzindex s1 = 0) by (rewrite G1; destruct (gzh_extra gzh); [reflexivity | apply GE; reflexivity]).
  destruct (name_chain gzh s1 t A1 S1 ltac:(lia) ltac:(intros; exact G1') E) as (H2 & S2 & R & P2).
  rewrite G1' in R. unfold d_extra, d_str in *. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma from_extra_busy : forall gzh s, ds_status s = BUSY_STATE -> from_extra gzh s = (s, None).
Proof.
  intros gzh s Hst. unfold from_extra.
  rewrite (extra_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  unfold from_name. rewrite (name_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  unfold from_comment. rewrite (comment_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  apply hcrc_other. rewrite Hst. sne.
Qed.

(** the header progress the record must agree with (a multi-call fact: the driver re-runs deflateReset before a
    deflateSetHeader on a used stream) *)
Definition gzp (gzh : gz_header) (s : deflate_state) : Prop :=
  (ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s)
  /\ (ds_status s = EXTRA_STATE -> gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535)
  /\ (ds_status s = EXTRA_STATE -> gzh_extra gzh = None -> ds_gzindex s = 0)
  /\ (ds_status s = NAME_STATE -> gzh_name gzh = None -> ds_gzindex s = 0).

(** the header bytes one call writes from the state's status to BUSY_STATE *)
Definition hdr_room (gzh : gz_header) (s : deflate_state) : Z :=
  let st := ds_status s in
  if st =? INIT_STATE then 2 + (if ds_strstart s =? 0 then 0 else 4)
  else if st =? GZIP_STATE then
    (if ds_gzhead s =? 0 then 10
     else 10 + match gzh_extra gzh with Some _ => 2 | None => 0 end + d_extra gzh 0 + d_str (gzh_name gzh) 0
          + d_str (gzh_comment gzh) 0 + d_hcrc gzh)
  else if st =? EXTRA_STATE then d_extra gzh (ds_gzindex s) + d_str (gzh_name gzh) 0 + d_str (gzh_comment gzh) 0 + d_hcrc gzh
  else if st =? NAME_STATE then d_str (gzh_name gzh) (ds_gzindex s) + d_str (gzh_comment gzh) 0 + d_hcrc gzh
  else if st =? COMMENT_STATE then d_str (gzh_comment gzh) (ds_gzindex s) + d_hcrc gzh
  else if st =? HCRC_STATE then d_hcrc gzh
  else 0.

(** rewrite every [ds_status x =? c] by its value under [HS : ds_status x = K] *)
Local Ltac st_rw x HS :=
  lazymatch type of HS with
  | ds_status x = ?K =>
      repeat match goal with
      | |- context [ds_status x =? ?c] =>
          let v := eval vm_compute in (K =? c) in
          let b := fresh "b" in
          assert (b : (ds_status x =? c) = v) by (rewrite HS; reflexivity);
          rewrite b; clear b
      end
  end.

(** a header pass that ends without returning leaves BUSY_STATE, the input count and lookahead, and had room for every
    header byte it wrote *)
Lemma f3g_acc : forall gzh s t, acc s -> ds_pending s = 0 -> gzp gzh s -> dstatus_ok (ds_status s) ->
  ds_status s <> FINISH_STATE -> f3g_spec gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ (ds_status s <> BUSY_STATE -> ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) = false -> hdr_room gzh s <= phi s)
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A P0 (G0 & GL & GE & GN) DS NF E. on_hyp E ltac:(unfold f3g_spec; cbv zeta).
  destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:IW.
  - (* INIT_STATE with wrap 0: BUSY_STATE, no header *)
    assert (SB : ds_status (set_status s BUSY_STATE) = BUSY_STATE) by reflexivity.
    on_hyp E ltac:(cbv beta iota; st_rw (set_status s BUSY_STATE) SB; cbv beta iota).
    rewrite (from_extra_busy gzh _ SB) in E. injection E as <-.
    unfold hk. proj_simp. split; [reflexivity|]. split; [reflexivity|]. split; [intros _ C; congruence | exact P0].
  - on_hyp E ltac:(cbv beta iota).
    unfold dstatus_ok in DS. destruct DS as [S|[S|[S|[S|[S|[S|[S|S]]]]]]];
      [| | | | | | | exfalso; apply NF; rewrite S; reflexivity].
    + (* INIT_STATE: the zlib header *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (deflate_zlib_header s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
      destruct (zlib_acc s s1 A P0 E1) as (A1 & R & H1 & S1 & P1).
      on_hyp E ltac:(st_rw s1 S1; cbv beta iota). rewrite (from_extra_busy gzh s1 S1) in E. injection E as <-.
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P1].
    + (* GZIP_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (Z.eqb_spec (ds_gzhead s) 0) as [H0 | H0].
      * on_hyp E ltac:(rewrite (deflate_gzip_header_g_null gzh s H0)).
        destruct (deflate_gzip_header s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
        destruct (gzip0_acc s s1 A P0 E1) as (A1 & R & H1 & S1 & P1).
        on_hyp E ltac:(st_rw s1 S1; cbv beta iota). rewrite (from_extra_busy gzh s1 S1) in E. injection E as <-.
        split; [assumption|]. split; [assumption|].
        split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; rewrite (proj2 (Z.eqb_eq _ _) H0); lia
               | exact P1].
      * destruct (deflate_gzip_header_g gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
        destruct (gzipg_acc gzh s s1 A P0 H0 E1) as (A1 & Ph1 & H1 & S1 & G1).
        on_hyp E ltac:(st_rw s1 S1; cbv beta iota).
        pose proof (land16 (gzh_extra_len gzh)) as L16.
        destruct (extra_chain gzh s1 t A1 S1 ltac:(lia) ltac:(intros; lia) ltac:(intros; exact G1) E)
          as (H2 & S2 & R & P2).
        rewrite G1 in R. split; [congruence|]. split; [assumption|].
        split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; rewrite (proj2 (Z.eqb_neq _ _) H0); lia
               | exact P2].
    + (* EXTRA_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (extra_chain gzh s t A S (G0 ltac:(rewrite S; sne)) (GL S) (GE S) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* NAME_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota).
      destruct (name_chain gzh s t A S (G0 ltac:(rewrite S; sne)) (GN S) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* COMMENT_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota; unfold from_name; rewrite (name_other gzh s) by (rewrite S; sne); cbv beta iota).
      destruct (comment_chain gzh s t A S (G0 ltac:(rewrite S; sne)) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* HCRC_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota; unfold from_name; rewrite (name_other gzh s) by (rewrite S; sne); cbv beta iota;
                     unfold from_comment; rewrite (comment_other gzh s) by (rewrite S; sne); cbv beta iota).
      destruct (hcrcst_acc gzh s t A S E) as (_ & R & H2 & S2 & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room, d_hcrc; st_rw s S; cbv beta iota; lia | exact P2].
    + (* BUSY_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota). rewrite (from_extra_busy gzh s S) in E. injection E as <-.
      split; [reflexivity|]. split; [assumption|]. split; [intros C; contradiction | exact P0].
Qed.

(* ===================================================================== *)
(** ** The guard's arithmetic against the header bytes *)
(* ===================================================================== *)

Lemma w64_le : forall x, 0 <= x -> 0 <= wrap64 x <= x.
Proof.
  intros x H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  split; [apply Z.mod_pos_bound; lia | apply Z.mod_le; lia].
Qed.

Lemma w64_id : forall x, 0 <= x < 2 ^ 64 -> wrap64 x = x.
Proof.
  intros x H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

(** name each innermost [wrap64 x] as a variable bounded by [0 <= w <= x] *)
Local Ltac w64_tac :=
  repeat match goal with
  | |- context [wrap64 ?x] =>
      lazymatch x with
      | context [wrap64 _] => fail
      | _ => let W := fresh "W" in assert (W : 0 <= wrap64 x <= x) by (apply w64_le; lia);
             let w := fresh "w" in set (w := wrap64 x) in *; clearbody w
      end
  end.

(** drop the header-record premises a case does not use, and fire the ones it does *)
Local Ltac gz_clean s :=
  repeat match goal with
  | H : ?a = ?a -> _ |- _ => specialize (H eq_refl)
  | H : Some _ <> None -> _ |- _ => specialize (H ltac:(discriminate))
  | H : Some _ = None -> _ |- _ => clear H
  | H : None <> None -> _ |- _ => clear H
  | H : ds_status s = ?K -> _, S : ds_status s = ?K |- _ => specialize (H S)
  | H : ds_status s = ?K -> _, S : ds_status s = ?K' |- _ => clear H
  end.

(** what the guard counts for the gzip header states is at most what they write (the record agreeing with the progress) *)
Lemma gz_left_room : forall gzh s, gzp gzh s ->
  ds_status s = GZIP_STATE \/ ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE
  \/ ds_status s = HCRC_STATE ->
  0 <= dslp_gz_left gzh s (ds_status s) <= hdr_room gzh s.
Proof.
  intros gzh s (G0 & GL & GE & GN) HS. pose proof (land16 (gzh_extra_len gzh)) as L16.
  destruct HS as [S|[S|[S|[S|S]]]];
    unfold dslp_gz_left, hdr_room, d_extra, d_str, d_hcrc; cbv zeta; st_rw s S; cbv beta iota;
    destruct (Z.eqb_spec (ds_gzhead s) 0) as [H0|H0];
    destruct (gzh_extra gzh) as [ex|] eqn:EX; destruct (gzh_name gzh) as [nm|] eqn:EN;
    destruct (gzh_comment gzh) as [cm|] eqn:EC; destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [HC|HC];
    cbv beta iota delta [orb andb negb DslZlib.is_some gz_str]; gz_clean s; w64_tac; lia.
Qed.

(* ===================================================================== *)
(** ** The guard's soundness: a call with a bad window that the guard lets through reaches no compressor *)
(* ===================================================================== *)

Lemma hdr_room_eq : forall gzh s t, ds_status t = ds_status s -> ds_strstart t = ds_strstart s ->
  ds_gzhead t = ds_gzhead s -> ds_gzindex t = ds_gzindex s -> hdr_room gzh t = hdr_room gzh s.
Proof. intros gzh s t A B C D. unfold hdr_room. rewrite A, B, C, D. reflexivity. Qed.

Lemma bb_range : forall b, 0 <= dslp_bit_bytes b <= 2.
Proof. intros b. unfold dslp_bit_bytes. destruct (16 <=? b); [lia|]. destruct (8 <=? b); lia. Qed.

(** the guard after its first checks, as a function of the room [out] and the bit count [bits] left by the pending flush *)
Definition g_tail (gzh : gz_header) (s : deflate_state) (ai flush out bits : Z) : bool :=
  let st := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then BUSY_STATE else ds_status s in
  let need := if st =? INIT_STATE then 2 + (if negb (ds_strstart s =? 0) then 4 else 0)
              else if (st =? GZIP_STATE) || (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE)
                      || (st =? HCRC_STATE)
              then dslp_gz_left gzh s st
              else if negb (ds_pending s =? 0) then wrap64 (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) else 0 in
  let hdr := negb (st =? BUSY_STATE) && negb (st =? FINISH_STATE) in
  if hdr && (out <? wrap64 (need + dslp_bit_bytes bits)) then false
  else
    let st := if hdr then BUSY_STATE else st in
    negb (ai =? 0) || negb (ds_lookahead s =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (st =? FINISH_STATE)).

Lemma guard_split : forall gzh s ai ao flush,
  dslp_deflate_bad gzh s ai ao flush =
  if negb (dslp_window_bad s) then false
  else if (flush <? 0) || (Z_BLOCK <? flush) || (ao =? 0) then false
  else if (ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH) then false
  else
    let pend := negb (ds_pending s =? 0) in
    let need0 := wrap64 (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) in
    if pend && (ao <=? need0) then false
    else if negb pend && (ai =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH) then false
    else if (ds_status s =? FINISH_STATE) && negb (ai =? 0) then false
    else g_tail gzh s ai flush (if pend then ao - need0 else ao)
           (if pend then (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8
                          else ds_bi_valid s)
            else ds_bi_valid s).
Proof. reflexivity. Qed.

(** close a goal [b = true] against [BC : b' = true] when both are boolean combinations of the same tests *)
Local Ltac bool_close BC :=
  revert BC; repeat match goal with |- context [?x =? ?y] => destruct (x =? y) end; cbn;
  intros; first [reflexivity | discriminate | congruence].

(** evaluate the goal's [a =? b] tests between closed constants (state codes) *)
Local Ltac const_eqb :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      let v := eval vm_compute in (a =? b) in
      lazymatch v with true => idtac | false => idtac end;
      let e := fresh "e" in assert (e : (a =? b) = v) by reflexivity; rewrite e; clear e
  end.

(** a FINISH_STATE stream reaches the compressor exactly when the guard's last test holds *)
Lemma g_tail_fin : forall gzh s s1 flush out bits, ds_status s = FINISH_STATE ->
  cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) -> ds_lookahead s1 = ds_lookahead s -> ds_status s1 = ds_status s ->
  blocks_cond s1 flush = true -> g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 flush out bits FI I1 L1 S1 BC. unfold blocks_cond in BC. rewrite I1, L1, S1 in BC.
  revert BC. st_rw s FI. intros BC. unfold g_tail. cbv zeta.
  do 3 (st_rw s FI; cbv beta iota delta [andb orb negb]). bool_close BC.
Qed.

(** a header pass that completes: the guard counted at most the room the header used, so its last test decides *)
Lemma g_tail_hdr : forall gzh s s1 s2 flush out bits,
  dstatus_ok (ds_status s) -> ds_status s <> FINISH_STATE -> gzp gzh s ->
  acc s1 -> ds_pending s1 = 0 -> ds_status s1 = ds_status s -> cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) ->
  ds_lookahead s1 = ds_lookahead s -> ds_gzindex s1 = ds_gzindex s -> ds_strstart s1 = ds_strstart s ->
  ds_gzhead s1 = ds_gzhead s -> ds_wrap s1 = ds_wrap s ->
  phi s1 = out - dslp_bit_bytes bits ->
  f3g_spec gzh s1 = (s2, None) -> blocks_cond s2 flush = true ->
  g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 s2 flush out bits DS NF GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F3 BC.
  assert (GP1 : gzp gzh s1) by (unfold gzp in *; rewrite S1, G1; exact GP).
  assert (DS1 : dstatus_ok (ds_status s1)) by (rewrite S1; exact DS).
  destruct (f3g_acc gzh s1 s2 A1 P1 GP1 DS1 ltac:(rewrite S1; exact NF) F3) as (H2 & S2 & R2 & _).
  unfold hk in H2. injection H2 as I2 L2.
  unfold blocks_cond in BC. rewrite I2, L2, I1, L1, S2 in BC. revert BC. const_eqb. intros BC.
  rewrite (hdr_room_eq gzh s s1 S1 T1 H1 G1), S1, W1 in R2.
  pose proof (bb_range bits) as BBr.
  unfold g_tail. cbv zeta.
  destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:IW.
  - cbv beta iota. const_eqb. cbv beta iota delta [negb andb orb]. bool_close BC.
  - cbv beta iota. assert (R3 : ds_status s <> BUSY_STATE -> hdr_room gzh s <= phi s1) by (intros X; exact (R2 X eq_refl)).
    clear R2.
    unfold dstatus_ok in DS. destruct DS as [S|[S|[S|[S|[S|[S|[S|S]]]]]]];
      [| | | | | | | exfalso; apply NF; exact S].
    7: { do 3 (st_rw s S; cbv beta iota delta [andb orb negb]). bool_close BC. }
    all: specialize (R3 ltac:(rewrite S; sne)).
    all: do 3 (st_rw s S; cbv beta iota delta [andb orb negb]).
    all: match goal with |- context [?o <? wrap64 (?nd + dslp_bit_bytes ?b)] =>
           assert (LT : (o <? wrap64 (nd + dslp_bit_bytes b)) = false) end.
    all: try apply Z.ltb_ge.
    1: { revert R3. unfold hdr_room. st_rw s S. cbv beta iota. intros R3.
         destruct (Z.eqb_spec (ds_strstart s) 0); cbv beta iota delta [negb] in *;
         match goal with |- wrap64 ?x <= _ => pose proof (w64_le x ltac:(lia)) end; lia. }
    all: try (pose proof (gz_left_room gzh s GP ltac:(rewrite S; unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia)) as GZ;
              pose proof (w64_le (dslp_gz_left gzh s (ds_status s) + dslp_bit_bytes bits) ltac:(lia)); lia).
    all: rewrite LT; cbv beta iota delta [andb]; const_eqb; cbv beta iota delta [negb andb orb]; bool_close BC.
Qed.

(** after the pending flush: the FINISH_STATE and header cases of f2_spec, given the state [s1] the flush left *)
Lemma refused_after_flush : forall gzh s s1 s' flush out bits,
  dstatus_ok (ds_status s) -> gzp gzh s ->
  acc s1 -> ds_pending s1 = 0 -> ds_status s1 = ds_status s -> cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) ->
  ds_lookahead s1 = ds_lookahead s -> ds_gzindex s1 = ds_gzindex s -> ds_strstart s1 = ds_strstart s ->
  ds_gzhead s1 = ds_gzhead s -> ds_wrap s1 = ds_wrap s -> phi s1 = out - dslp_bit_bytes bits ->
  match (if ds_status s =? FINISH_STATE then F2Fin s1 else F2Hdr s1) with
  | F2Ret s'' rc => FrontRet s'' rc
  | F2Fin s'' => blocks_or_idle s'' flush
  | F2Hdr s'' => match f3g_spec gzh s'' with (s3, Some rc) => FrontRet s3 rc | (s3, None) => blocks_or_idle s3 flush end
  end = FrontBlocks s' ->
  g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 s' flush out bits DS GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F.
  destruct (Z.eqb_spec (ds_status s) FINISH_STATE) as [FI | FI]; on_hyp F ltac:(cbv beta iota).
  - on_hyp F ltac:(unfold blocks_or_idle).
    destruct (blocks_cond s1 flush) eqn:BC; [| destruct (flush =? Z_NO_FLUSH); discriminate].
    exact (g_tail_fin gzh s s1 flush out bits FI I1 L1 S1 BC).
  - destruct (f3g_spec gzh s1) as [s2 [rc|]] eqn:F3; [discriminate|].
    on_hyp F ltac:(unfold blocks_or_idle).
    destruct (blocks_cond s2 flush) eqn:BC; [| destruct (flush =? Z_NO_FLUSH); discriminate].
    exact (g_tail_hdr gzh s s1 s2 flush out bits DS FI GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F3 BC).
Qed.

(** THE GUARD'S SOUNDNESS: with a bad window, a deflate call that would reach the compressor (deflate_blocks' body)
    is one the 14x guard refuses.  Single-state premises: the counter ranges ([acc]) and the header record agreeing
    with the header progress ([gzp]). *)
Theorem bad_window_refused : forall gzh s flush s',
  acc s -> gzp gzh s -> dslp_window_bad s = true ->
  front_spec_g gzh s flush = FrontBlocks s' ->
  dslp_deflate_bad gzh s (cs_avail_in (ds_strm s)) (cs_avail_out (ds_strm s)) flush = true.
Proof.
  intros gzh s flush s' A GP W F.
  pose proof A as (Ab & Ap & Ao & As & Aw).
  on_hyp F ltac:(unfold front_spec_g, f1_spec).
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)) eqn:C1; [discriminate|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:C2; [discriminate|].
  destruct (cs_avail_out (ds_strm s) =? 0) eqn:C3; [discriminate|].
  apply orb_false_iff in C1 as [C1 C1c]. apply orb_false_iff in C1 as [C1a C1b].
  assert (DS : dstatus_ok (ds_status s)) by (apply deflateStateCheck_ok; exact C1a).
  assert (O1 : cs_avail_out (ds_strm s) <> 0) by (apply Z.eqb_neq; exact C3).
  rewrite guard_split, W, C1c, C1b, C3, C2. cbn [negb andb orb].
  on_hyp F ltac:(cbn [negb andb orb]; unfold f2_spec; cbv zeta).
  set (s0 := set_last_flush s flush) in F.
  assert (K0 : ds_pending s0 = ds_pending s /\ ds_strm s0 = ds_strm s /\ ds_bi_valid s0 = ds_bi_valid s
               /\ ds_status s0 = ds_status s /\ ds_lookahead s0 = ds_lookahead s /\ ds_gzindex s0 = ds_gzindex s
               /\ ds_wrap s0 = ds_wrap s /\ ds_strstart s0 = ds_strstart s /\ ds_gzhead s0 = ds_gzhead s
               /\ ds_pending_buf_size s0 = ds_pending_buf_size s) by (unfold s0; proj_simp; repeat split; reflexivity).
  clearbody s0. destruct K0 as (K0p & K0s & K0b & K0st & K0l & K0g & K0w & K0t & K0h & K0z).
  assert (A0 : acc s0) by (unfold acc in *; rewrite K0p, K0s, K0b, K0z; exact A).
  on_hyp F ltac:(rewrite ?K0p, ?K0s, ?K0st).
  pose proof (bb_range (ds_bi_valid s)) as BBs.
  destruct (Z.eqb_spec (ds_pending s) 0) as [P0 | P0].
  - (* nothing pending: no flush *)
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    destruct ((cs_avail_in (ds_strm s) =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH)) eqn:C5;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]; rewrite ?K0st, ?K0s).
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:C4;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    apply (refused_after_flush gzh s s0 s' flush (cs_avail_out (ds_strm s)) (ds_bi_valid s) DS GP A0
             ltac:(rewrite K0p; exact P0) K0st ltac:(rewrite K0s; reflexivity) K0l K0g K0t K0h K0w
             ltac:(unfold phi; rewrite K0s, K0p, K0b, P0; lia) F).
  - (* pending bytes: the flush, which must leave room *)
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]; cbv zeta).
    pose proof A0 as (Ab0 & Ap0 & Ao0 & As0 & Aw0).
    pose proof (flush_pending_counts s0 Ab0 ltac:(lia) Ao0 ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    cbv zeta in Q1, Q2. rewrite K0p, K0s, K0b in Q1, Q2. rewrite K0s in Q3. rewrite K0st in Q4. rewrite K0l in Q5.
    pose proof (fp_keep s0) as (Kg & Kz & Kt & Kh & Kw).
    set (s1 := flush_pending s0) in *. clearbody s1.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [O0 | O0];
      [on_hyp F ltac:(cbn [negb andb orb]); discriminate|].
    on_hyp F ltac:(cbn [negb andb orb]; rewrite Q4, Q3).
    assert (P1 : ds_pending s1 = 0) by lia.
    assert (OS : cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) - (ds_pending s + dslp_bit_bytes (ds_bi_valid s)))
      by lia.
    rewrite (w64_id (ds_pending s + dslp_bit_bytes (ds_bi_valid s))) by lia.
    rewrite (proj2 (Z.leb_gt (cs_avail_out (ds_strm s)) (ds_pending s + dslp_bit_bytes (ds_bi_valid s))) ltac:(lia)).
    cbn [negb andb orb].
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:C4;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    assert (BB0 : dslp_bit_bytes (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8
                                  else ds_bi_valid s) = 0)
      by (apply bb_small; destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|]; destruct (Z.leb_spec 8 (ds_bi_valid s)); lia).
    assert (A1 : acc s1) by (unfold acc in *; rewrite P1, Kz, K0z; lia).
    apply (refused_after_flush gzh s s1 s' flush
             (cs_avail_out (ds_strm s) - (ds_pending s + dslp_bit_bytes (ds_bi_valid s)))
             (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8 else ds_bi_valid s)
             DS GP A1 P1 ltac:(rewrite Q4; reflexivity) Q3 Q5
             ltac:(rewrite Kg; exact K0g) ltac:(rewrite Kt; exact K0t) ltac:(rewrite Kh; exact K0h)
             ltac:(rewrite Kw; exact K0w)
             ltac:(unfold phi; rewrite BB0, P1, (bb_small (ds_bi_valid s1)) by lia; lia) F).
Qed.

(** the form the bridge uses: a call the guard lets through with a bad window ends in FrontRet or FrontIdle *)
Corollary guard_no_blocks : forall gzh s flush s', acc s -> gzp gzh s -> dslp_window_bad s = true ->
  dslp_deflate_bad gzh s (cs_avail_in (ds_strm s)) (cs_avail_out (ds_strm s)) flush = false ->
  front_spec_g gzh s flush <> FrontBlocks s'.
Proof. intros gzh s flush s' A G W B F. rewrite (bad_window_refused gzh s flush s' A G W F) in B. discriminate. Qed.
