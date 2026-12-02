(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 1: the normalization.
   DeflateInv's DI is a null-record invariant: dcfg's cf_gzhead (gzhead = 0) and dinv's di_live (status not EXTRA /
   NAME / COMMENT / HCRC). The header states touch only the pending bytes, gzindex, last_flush, the stream's adler and
   the status, so a header-path state is checked against DI through [hn]: gzhead read as 0 and a header status read as
   BUSY. DIG s := DI (hn s) is FG's state premise (MIG); on a state off the header path with no record it is DI.
   Here: [hn] and the ops that commute with it (every op but the header states' own status writes). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr1 RefDeflateHdr2 DeflInvCore.
Import ListNotations.
Local Open Scope Z_scope.

(** a header status read as BUSY *)
Definition hst (st : Z) : Z :=
  if (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE) then BUSY_STATE else st.

(** the status and the record pointer overwritten *)
Definition sg (v g : Z) (s : deflate_state) : deflate_state := set_gzhead (set_status s v) g.

(** the bit buffer cleared *)
Definition zb (s : deflate_state) : deflate_state := set_bi_valid (set_bi_buf s 0) 0.

(** a header status *)
Definition hdr4 (st : Z) : bool := (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE).

(** where DI's di_pop is not kept: a header status (the header may fill pending_buf while deflatePrime's bits are
    held), or held bits beside bytes still pending (a header call's need_room return) *)
Definition hz (s : deflate_state) : bool :=
  hdr4 (ds_status s)
  || (negb (ds_pending s =? 0) && (ds_bi_valid s <? 8) && negb ((ds_status s =? INIT_STATE) || (ds_status s =? GZIP_STATE))).

(** the normalization: no record, a header status read as BUSY, the bits cleared where hz holds *)
Definition hs (s : deflate_state) : deflate_state := sg (hst (ds_status s)) 0 s.
Definition hn (s : deflate_state) : deflate_state := if hz s then zb (hs s) else hs s.

(** FG's state premise *)
Definition DIG (s : deflate_state) : Prop :=
  DI (hn s) /\ 0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16
  /\ (hdr4 (ds_status s) = true -> ds_bi_valid s < 8 /\ ds_sym_next s = 0 /\ ds_wrap s = 2)
  /\ (ds_status s = GZIP_STATE -> ds_bi_valid s < 8).

(* ===================================================================== *)
(** ** The ops that commute with [sg] *)
(* ===================================================================== *)

Lemma sg_status : forall v g s, ds_status (sg v g s) = v. Proof. intros v g []; reflexivity. Qed.
Lemma sg_gzhead : forall v g s, ds_gzhead (sg v g s) = g. Proof. intros v g []; reflexivity. Qed.
Lemma sg_put_byte : forall v g s c, put_byte (sg v g s) c = sg v g (put_byte s c). Proof. intros v g [] c; reflexivity. Qed.
Lemma sg_last_flush : forall v g s x, set_last_flush (sg v g s) x = sg v g (set_last_flush s x).
Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_strm : forall v g s x, set_strm (sg v g s) x = sg v g (set_strm s x). Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_strm_get : forall v g s, ds_strm (sg v g s) = ds_strm s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_pending : forall v g s x, set_pending (sg v g s) x = sg v g (set_pending s x). Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_pending_buf : forall v g s x, set_pending_buf (sg v g s) x = sg v g (set_pending_buf s x).
Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_pending_out : forall v g s x, set_pending_out (sg v g s) x = sg v g (set_pending_out s x).
Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_gzindex : forall v g s x, set_gzindex (sg v g s) x = sg v g (set_gzindex s x). Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_bi_buf : forall v g s x, set_bi_buf (sg v g s) x = sg v g (set_bi_buf s x). Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_bi_valid : forall v g s x, set_bi_valid (sg v g s) x = sg v g (set_bi_valid s x). Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_status_set : forall v g s x, sg v g (set_status s x) = sg v g s. Proof. intros v g [] x; reflexivity. Qed.
Lemma sg_gzhead_set : forall v g s x, sg v g (set_gzhead s x) = sg v g s. Proof. intros v g [] x; reflexivity. Qed.

(** the fields no header op writes, read through [sg] *)
Lemma sg_pending_get : forall v g s, ds_pending (sg v g s) = ds_pending s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_pending_out_get : forall v g s, ds_pending_out (sg v g s) = ds_pending_out s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_pending_buf_get : forall v g s, ds_pending_buf (sg v g s) = ds_pending_buf s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_pbs_get : forall v g s, ds_pending_buf_size (sg v g s) = ds_pending_buf_size s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_gzindex_get : forall v g s, ds_gzindex (sg v g s) = ds_gzindex s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_bi_valid_get : forall v g s, ds_bi_valid (sg v g s) = ds_bi_valid s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_bi_buf_get : forall v g s, ds_bi_buf (sg v g s) = ds_bi_buf s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_wrap_get : forall v g s, ds_wrap (sg v g s) = ds_wrap s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_last_flush_get : forall v g s, ds_last_flush (sg v g s) = ds_last_flush s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_sym_next_get : forall v g s, ds_sym_next (sg v g s) = ds_sym_next s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_level_get : forall v g s, ds_level (sg v g s) = ds_level s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_strategy_get : forall v g s, ds_strategy (sg v g s) = ds_strategy s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_lookahead_get : forall v g s, ds_lookahead (sg v g s) = ds_lookahead s. Proof. intros v g []; reflexivity. Qed.
Lemma sg_strstart_get : forall v g s, ds_strstart (sg v g s) = ds_strstart s. Proof. intros v g []; reflexivity. Qed.

Lemma sg_put_short : forall v g s w, put_short (sg v g s) w = sg v g (put_short s w).
Proof. intros v g s w. unfold put_short. rewrite !sg_put_byte. reflexivity. Qed.

Lemma sg_bi_flush : forall v g s, bi_flush (sg v g s) = sg v g (bi_flush s).
Proof.
  intros v g s. unfold bi_flush. rewrite sg_bi_valid_get, sg_bi_buf_get.
  destruct (ds_bi_valid s =? 16); [rewrite sg_put_short, sg_bi_buf, sg_bi_valid; reflexivity|].
  destruct (8 <=? ds_bi_valid s); [rewrite sg_put_byte, sg_bi_buf, sg_bi_valid; reflexivity | reflexivity].
Qed.

Lemma sg_flush_pending : forall v g s, flush_pending (sg v g s) = sg v g (flush_pending s).
Proof.
  intros v g s. unfold flush_pending, tr_flush_bits. rewrite sg_bi_flush. set (t := bi_flush s). clearbody t.
  cbv zeta. rewrite sg_pending_get, sg_strm_get, sg_pending_buf_get, sg_pending_out_get.
  destruct (_ =? 0); [reflexivity|].
  rewrite sg_pending_out, sg_strm, sg_pending, sg_pending_get.
  destruct (_ =? 0); [rewrite sg_pending_out; reflexivity | reflexivity].
Qed.

Lemma sg_crc_pending : forall v g s b, crc_pending (sg v g s) b = sg v g (crc_pending s b).
Proof. intros v g s b. unfold crc_pending. rewrite sg_strm_get, sg_pending_buf_get, sg_pending_get, sg_strm. reflexivity. Qed.

Lemma sg_hcrc_update : forall v g gzh s b, hcrc_update gzh (sg v g s) b = sg v g (hcrc_update gzh s b).
Proof.
  intros v g gzh s b. unfold hcrc_update. rewrite sg_pending_get.
  destruct (_ && _); [apply sg_crc_pending | reflexivity].
Qed.

Lemma sg_copy_extra : forall v g gzh s n, copy_extra gzh (sg v g s) n = sg v g (copy_extra gzh s n).
Proof.
  intros v g gzh s n. unfold copy_extra. rewrite sg_pending_buf_get, sg_pending_get, sg_gzindex_get, sg_pending_buf.
  reflexivity.
Qed.

Lemma sg_err_return : forall v g s e, err_return (sg v g s) e = (sg v g (fst (err_return s e)), e).
Proof. intros v g s e. unfold err_return. rewrite sg_strm_get, sg_strm. reflexivity. Qed.

(* ===================================================================== *)
(** ** [hn] across the ops that keep the status *)
(* ===================================================================== *)

(** [zb] across the ops that leave the bits alone *)
Lemma zb_put_byte : forall s c, put_byte (zb s) c = zb (put_byte s c). Proof. intros [] c; reflexivity. Qed.
Lemma zb_last_flush : forall s x, set_last_flush (zb s) x = zb (set_last_flush s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_strm : forall s x, set_strm (zb s) x = zb (set_strm s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_pending : forall s x, set_pending (zb s) x = zb (set_pending s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_pending_buf : forall s x, set_pending_buf (zb s) x = zb (set_pending_buf s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_pending_out : forall s x, set_pending_out (zb s) x = zb (set_pending_out s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_gzindex : forall s x, set_gzindex (zb s) x = zb (set_gzindex s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_status : forall s x, set_status (zb s) x = zb (set_status s x). Proof. intros [] x; reflexivity. Qed.
Lemma zb_sg : forall v g s, sg v g (zb s) = zb (sg v g s). Proof. intros v g []; reflexivity. Qed.
Lemma zb_strm_get : forall s, ds_strm (zb s) = ds_strm s. Proof. intros []; reflexivity. Qed.
Lemma zb_pending_get : forall s, ds_pending (zb s) = ds_pending s. Proof. intros []; reflexivity. Qed.
Lemma zb_pending_out_get : forall s, ds_pending_out (zb s) = ds_pending_out s. Proof. intros []; reflexivity. Qed.
Lemma zb_pending_buf_get : forall s, ds_pending_buf (zb s) = ds_pending_buf s. Proof. intros []; reflexivity. Qed.
Lemma zb_gzindex_get : forall s, ds_gzindex (zb s) = ds_gzindex s. Proof. intros []; reflexivity. Qed.
Lemma zb_status_get : forall s, ds_status (zb s) = ds_status s. Proof. intros []; reflexivity. Qed.
Lemma zb_bi_valid_get : forall s, ds_bi_valid (zb s) = 0. Proof. intros []; reflexivity. Qed.

Lemma zb_crc_pending : forall s b, crc_pending (zb s) b = zb (crc_pending s b).
Proof. intros s b. unfold crc_pending. rewrite zb_strm_get, zb_pending_buf_get, zb_pending_get, zb_strm. reflexivity. Qed.

Lemma zb_hcrc_update : forall gzh s b, hcrc_update gzh (zb s) b = zb (hcrc_update gzh s b).
Proof. intros gzh s b. unfold hcrc_update. rewrite zb_pending_get. destruct (_ && _); [apply zb_crc_pending | reflexivity]. Qed.

Lemma zb_copy_extra : forall gzh s n, copy_extra gzh (zb s) n = zb (copy_extra gzh s n).
Proof. intros gzh s n. unfold copy_extra. rewrite zb_pending_buf_get, zb_pending_get, zb_gzindex_get, zb_pending_buf. reflexivity. Qed.

(** fewer than 8 held bits: bi_flush writes nothing, so flush_pending reads no bit *)
Lemma bi_flush_small : forall s, ds_bi_valid s < 8 -> bi_flush s = s.
Proof.
  intros s B. unfold bi_flush.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|_]; [lia|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [E|_]; [lia | reflexivity].
Qed.

Lemma zb_flush_pending : forall s, ds_bi_valid s < 8 -> flush_pending (zb s) = zb (flush_pending s).
Proof.
  intros s B. unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s B), (bi_flush_small (zb s)) by (rewrite zb_bi_valid_get; lia).
  cbv zeta. rewrite zb_pending_get, zb_strm_get, zb_pending_buf_get, zb_pending_out_get.
  destruct (_ =? 0); [reflexivity|].
  rewrite zb_pending_out, zb_strm, zb_pending, zb_pending_get.
  destruct (_ =? 0); [rewrite zb_pending_out; reflexivity | reflexivity].
Qed.

Lemma hst_header : forall st, st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE ->
  hst st = BUSY_STATE.
Proof.
  intros st H. unfold hst. destruct H as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

Lemma hst_other : forall st, st <> EXTRA_STATE -> st <> NAME_STATE -> st <> COMMENT_STATE -> st <> HCRC_STATE ->
  hst st = st.
Proof.
  intros st H1 H2 H3 H4. unfold hst.
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq _ _) H2), (proj2 (Z.eqb_neq _ _) H3), (proj2 (Z.eqb_neq _ _) H4).
  reflexivity.
Qed.

(** deflateStateCheck accepts a state iff it accepts its normalization *)
Lemma hn_status : forall s, ds_status (hn s) = hst (ds_status s).
Proof. intros s. unfold hn, hs. destruct (hz s); [rewrite zb_status_get|]; apply sg_status. Qed.

Lemma hn_strm : forall s, ds_strm (hn s) = ds_strm s.
Proof. intros s. unfold hn, hs. destruct (hz s); [rewrite zb_strm_get|]; apply sg_strm_get. Qed.

(** an op that keeps the status, the pending count and the bits commutes with [hn] when it commutes with [sg] and
    [zb] *)
Lemma hn_op : forall (op : deflate_state -> deflate_state) s,
  (forall v g t, op (sg v g t) = sg v g (op t)) -> (forall t, op (zb t) = zb (op t)) ->
  ds_status (op s) = ds_status s -> ds_pending (op s) = ds_pending s -> ds_bi_valid (op s) = ds_bi_valid s ->
  hn (op s) = op (hn s).
Proof.
  intros op s Hsg Hzb Es Ep Eb. unfold hn, hs, hz. rewrite Es, Ep, Eb.
  destruct (hdr4 (ds_status s) || _); [rewrite Hzb|]; rewrite Hsg; reflexivity.
Qed.

Lemma check_hn : forall s, deflateStateCheck (hn s) = deflateStateCheck s.
Proof.
  intros s. unfold deflateStateCheck. rewrite hn_status.
  destruct (Z.eq_dec (ds_status s) EXTRA_STATE) as [E|N1]; [rewrite E; reflexivity|].
  destruct (Z.eq_dec (ds_status s) NAME_STATE) as [E|N2]; [rewrite E; reflexivity|].
  destruct (Z.eq_dec (ds_status s) COMMENT_STATE) as [E|N3]; [rewrite E; reflexivity|].
  destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|N4]; [rewrite E; reflexivity|].
  rewrite (hst_other _ N1 N2 N3 N4). reflexivity.
Qed.

Lemma hst_finish : forall st, (hst st =? FINISH_STATE) = (st =? FINISH_STATE).
Proof.
  intros st. unfold hst.
  destruct (Z.eqb_spec st EXTRA_STATE) as [->|N1]; [reflexivity|].
  destruct (Z.eqb_spec st NAME_STATE) as [->|N2]; [reflexivity|].
  destruct (Z.eqb_spec st COMMENT_STATE) as [->|N3]; [reflexivity|].
  destruct (Z.eqb_spec st HCRC_STATE) as [->|N4]; reflexivity.
Qed.

(** f1 and f2 commute with [hn]: they read the status only against FINISH_STATE (and through deflateStateCheck) *)
Lemma f1_hn : forall s f,
  f1_spec (hn s) f = match f1_spec s f with Some (a, c) => Some (hn a, c) | None => None end.
Proof.
  intros s f. unfold f1_spec. rewrite check_hn, hn_status, hst_finish, hn_strm.
  assert (ER : forall e, err_return (hn s) e = (hn (fst (err_return s e)), e)).
  { intros e. unfold err_return. cbn [fst]. rewrite hn_strm. f_equal. symmetry.
    apply (hn_op (fun t => set_strm t (cset_msg (ds_strm s) (MSG_ERR e)))); intros; try reflexivity;
      first [apply sg_strm | apply zb_strm]. }
  destruct (deflateStateCheck s || (Z_BLOCK <? f) || (f <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH));
    [| destruct (cs_avail_out (ds_strm s) =? 0); [| reflexivity]];
    rewrite ER; unfold err_return; reflexivity.
Qed.
