(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 2: the header states'
   primitive steps keep DeflInvCore's dcore of the normalized state (ZdDeflInvGU.hn). In a header status hn s is
   zb (sg BUSY_STATE 0 s), and every primitive but the status write commutes with it, so CORE's own lemmas
   (dcore_put_byte, dcore_set_adler, dcore_fp_any, dcore_set_last_flush, dcore_ep0) run on hn s. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz FillWinModel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hst_hdr : forall st, hdr4 st = true -> hst st = BUSY_STATE.
Proof. intros st H. unfold hst. unfold hdr4 in H. rewrite H. reflexivity. Qed.

Lemma hn_hdr : forall s, hdr4 (ds_status s) = true -> hn s = zb (sg BUSY_STATE 0 s).
Proof. intros s H. unfold hn, hz, hs. rewrite H, (hst_hdr _ H). reflexivity. Qed.

(** an op that keeps a header status commutes with [hn] when it commutes with [sg] and [zb] *)
Lemma hn_hdr_op : forall (op : deflate_state -> deflate_state) s,
  (forall v g t, op (sg v g t) = sg v g (op t)) -> (forall t, op (zb t) = zb (op t)) ->
  hdr4 (ds_status s) = true -> ds_status (op s) = ds_status s -> hn (op s) = op (hn s).
Proof.
  intros op s Hsg Hzb H Es. rewrite (hn_hdr s H), (hn_hdr (op s)) by (rewrite Es; exact H).
  rewrite Hzb, Hsg. reflexivity.
Qed.

(** the normalized header state, field by field *)
Lemma zs_proj : forall s, let t := zb (sg BUSY_STATE 0 s) in
  ds_status t = BUSY_STATE /\ ds_bi_valid t = 0 /\ ds_pending t = ds_pending s /\ ds_pending_out t = ds_pending_out s
  /\ ds_sym_next t = ds_sym_next s /\ ds_strm t = ds_strm s /\ ds_wrap t = ds_wrap s
  /\ ds_pending_buf t = ds_pending_buf s /\ ds_pending_buf_size t = ds_pending_buf_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_lookahead t = ds_lookahead s /\ ds_last_flush t = ds_last_flush s.
Proof. intros s. destruct s. cbn. repeat split. Qed.

Lemma put_byte_status : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_pout : forall s c, ds_pending_out (put_byte s c) = ds_pending_out s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_sym : forall s c, ds_sym_next (put_byte s c) = ds_sym_next s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_strm : forall s c, ds_strm (put_byte s c) = ds_strm s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_wrap : forall s c, ds_wrap (put_byte s c) = ds_wrap s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_bv : forall s c, ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. intros [] c; reflexivity. Qed.

Local Ltac split_ifs := repeat match goal with |- context [if ?b then _ else _] => destruct b end.

(** what flush_pending keeps *)
Lemma fp_keep : forall s, ds_status (flush_pending s) = ds_status s /\ ds_wrap (flush_pending s) = ds_wrap s
  /\ ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_sym_next (flush_pending s) = ds_sym_next s
  /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s /\ ds_last_flush (flush_pending s) = ds_last_flush s.
Proof.
  intros s. destruct s. unfold flush_pending, tr_flush_bits, bi_flush, put_short, put_byte. cbn. split_ifs; cbn; repeat split.
Qed.

Section G.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** put_byte in a header status, with room *)
  Lemma G_put_byte : forall s c, hdr4 (ds_status s) = true -> dc (hn s) -> ds_sym_next s = 0 ->
    ds_pending_out s + ds_pending s + 1 <= PBL -> dc (hn (put_byte s c)).
  Proof.
    intros s c H D SN R.
    rewrite (hn_hdr_op (fun t => put_byte t c) s); [| intros; apply sg_put_byte | intros; apply zb_put_byte | exact H
                                                  | apply put_byte_status].
    rewrite (hn_hdr s H) in D |- *.
    pose proof (zs_proj s) as (St & Bv & Pd & Po & Sn & _). cbv zeta in *.
    eapply dcore_put_byte; [exact HPBL | exact D | rewrite Sn; exact SN | rewrite St; discriminate | rewrite St; discriminate |].
    rewrite Po, Pd, Bv. lia.
  Qed.

  (** flush_pending in a header status (fewer than 8 bits held: it reads no bit) *)
  Lemma G_flush : forall s, hdr4 (ds_status s) = true -> ds_bi_valid s < 8 -> dc (hn s) -> ds_sym_next s = 0 ->
    let s' := flush_pending s in
    dc (hn s') /\ (cs_avail_out (ds_strm s') <> 0 -> ds_pending s' = 0 /\ ds_pending_out s' = 0)
    /\ (ds_pending s' = 0 -> ds_pending_out s' = 0)
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) /\ cs_avail_out (ds_strm s') <= cs_avail_out (ds_strm s)
    /\ ds_status s' = ds_status s /\ ds_bi_valid s' = ds_bi_valid s.
  Proof.
    intros s H B D SN. cbv zeta.
    pose proof (fp_keep s) as (Fs & _).
    assert (FB : ds_bi_valid (flush_pending s) = ds_bi_valid s).
    { unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s B). cbv zeta.
      destruct s; cbn; split_ifs; reflexivity. }
    assert (E : flush_pending (zb (sg BUSY_STATE 0 s)) = zb (sg BUSY_STATE 0 (flush_pending s))).
    { rewrite (zb_flush_pending (sg BUSY_STATE 0 s)) by (rewrite sg_bi_valid_get; exact B). rewrite sg_flush_pending.
      reflexivity. }
    rewrite (hn_hdr (flush_pending s)) by (rewrite Fs; exact H).
    rewrite (hn_hdr s H) in D.
    pose proof (zs_proj s) as (_ & _ & _ & _ & Sn & _).
    pose proof (dcore_fp_any ws hs PBL ILEN OCAP tot0 HPBL _ D ltac:(rewrite Sn; exact SN)) as FP. cbv zeta in FP.
    rewrite E in FP.
    pose proof (zs_proj (flush_pending s)) as (_ & _ & Pd' & Po' & _ & Sm' & _).
    pose proof (zs_proj s) as (_ & _ & _ & _ & _ & Sm & _).
    destruct FP as (D' & A & P & _ & _ & _ & _ & _ & _ & _ & Ai & Ao & _).
    rewrite Pd', Po', Sm' in *. rewrite Sm in Ai, Ao.
    split; [exact D'|]. split; [exact A|]. split; [exact P|]. split; [exact Ai|]. split; [exact Ao|].
    split; [exact Fs | exact FB].
  Qed.

  (** set_last_flush, in any status *)
  Lemma G_last_flush : forall s v, dc (hn s) -> -2 <= v <= 5 -> dc (hn (set_last_flush s v)).
  Proof.
    intros s v D V.
    rewrite (hn_op (fun t => set_last_flush t v) s); [| intros; apply sg_last_flush | intros; apply zb_last_flush
                                                    | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
    apply dcore_set_last_flush; assumption.
  Qed.

  (** the stream's adler (crc32 in the header states), in any status, a value below 2^32 at wrap 2 *)
  Lemma G_adler : forall s a, dc (hn s) -> ds_wrap s = 2 -> 0 <= a < 2 ^ 32 ->
    dc (hn (set_strm s (cset_adler (ds_strm s) a))).
  Proof.
    intros s a D W A.
    rewrite (hn_op (fun t => set_strm t (cset_adler (ds_strm s) a)) s); [| intros; apply sg_strm | intros; apply zb_strm
                                                    | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
    assert (Wn : ds_wrap (hn s) = 2).
    { unfold hn, ZdDeflInvGU.hs. destruct (hz s); [unfold zb|]; rewrite ?sg_wrap_get; destruct s; exact W. }
    assert (Sm : ds_strm (hn s) = ds_strm s) by apply hn_strm.
    rewrite <- Sm. apply dcore_set_adler; [exact D | exact A | intros X; rewrite Wn in X; discriminate | intros _; exact A].
  Qed.

  (** the header CRC over the pending bytes from [beg] (wrap 2) *)
  Lemma G_hcrc : forall gzh s beg, dc (hn s) -> ds_wrap s = 2 -> 0 <= beg -> dc (hn (hcrc_update gzh s beg)).
  Proof.
    intros gzh s beg D W B0. unfold hcrc_update.
    destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)) eqn:C; [|exact D].
    apply andb_true_iff in C as [_ C]. apply Z.ltb_lt in C.
    unfold crc_pending. apply G_adler; [exact D | exact W |].
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & Lb & Pp & Po & Pop & Bvr & _).
    pose proof (ct_pb _ (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D))) as U.
    assert (Eb : ds_pending_buf (hn s) = ds_pending_buf s /\ ds_pending (hn s) = ds_pending s
                 /\ ds_pending_out (hn s) = ds_pending_out s)
      by (unfold hn, ZdDeflInvGU.hs; destruct (hz s); destruct s; cbn; repeat split).
    destruct Eb as (Eb & Ep & Eo). rewrite Eb in U, Lb. rewrite Ep in Pp, Pop. rewrite Eo in Po, Pop.
    apply crc32_upd_range. intros b Hb.
    refine (proj1 (Forall_forall _ _) (u8a_slice _ _ _ U _) b Hb). intros _. lia.
  Qed.

  (** the EXTRA copy: [n] record bytes appended at pending (pending_out 0) *)
  Lemma G_copy : forall gzh s n, hdr4 (ds_status s) = true -> dc (hn s) -> ds_sym_next s = 0 -> ds_pending_out s = 0 ->
    0 <= n -> ds_pending s + n <= PBL ->
    Forall (fun b => 0 <= b < 256) (buf_take (match gzh_extra gzh with Some l => l | None => [] end) (ds_gzindex s) n) ->
    dc (hn (set_pending (copy_extra gzh s n) (ds_pending s + n))).
  Proof.
    intros gzh s n H D SN P0 N R BY.
    set (s' := set_pending (copy_extra gzh s n) (ds_pending s + n)).
    assert (H' : hdr4 (ds_status s') = true) by (unfold s'; destruct s; exact H).
    rewrite (hn_hdr s' H'). rewrite (hn_hdr s H) in D.
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & Lb & Pp & _).
    pose proof (zs_proj s) as (St & Bv & Pd & Po & Sn & _).
    pose proof (ct_pb _ (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D))) as U0.
    eapply dcore_ep0; [exact D | rewrite Sn; exact SN | | | | | | | | |].
    - unfold eproj, ezap, s', copy_extra. destruct s; cbn. rewrite arr_len_upd. reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold s', copy_extra. destruct s; cbn in *. constructor; cbn; try assumption.
      apply u8a_upd; assumption.
    - unfold s'. destruct s; cbn; lia.
    - unfold s'. destruct s; cbn; lia.
    - unfold s'. destruct s; cbn in *; lia.
    - unfold s'. destruct s; cbn in *. lia.
    - intros _. destruct s; cbn in *. exact P0.
    - intros X. exfalso. destruct s; cbn in *. exact (X P0).
    - rewrite St. intros [X|X]; discriminate X.
  Qed.

  (** clearing the bits keeps dcore (in a status other than INIT / GZIP) *)
  Lemma G_zb : forall t, dc t -> ds_sym_next t = 0 -> ds_status t <> INIT_STATE -> ds_status t <> GZIP_STATE -> dc (zb t).
  Proof.
    intros t D SN NI NG.
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & _ & Pp & Po & Pop & Bvr & _).
    pose proof (di_po0 _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as P0.
    eapply dcore_ep0; [exact D | exact SN | | | | | | | | |].
    - unfold eproj, ezap, zb. destruct t; reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold zb. destruct t; cbn in *. constructor; cbn; assumption.
    - unfold zb. destruct t; cbn; lia.
    - unfold zb. destruct t; cbn; lia.
    - unfold zb. destruct t; cbn in *; lia.
    - unfold zb. destruct t; cbn in *; lia.
    - unfold zb. destruct t; cbn in *. exact P0.
    - unfold zb. destruct t; cbn in *. intros _. lia.
    - intros [X|X]; contradiction.
  Qed.

  (** back from cleared bits: with nothing pending, any 0 .. 16 bits fit *)
  Lemma G_unzb : forall t, dc (zb t) -> ds_sym_next t = 0 -> 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    ds_pending t = 0 -> ds_pending_out t = 0 -> ds_status t <> INIT_STATE -> ds_status t <> GZIP_STATE -> dc t.
  Proof.
    intros t D SN Bv Bb P0 Po0 NI NG.
    eapply dcore_ep0; [exact D | unfold zb; destruct t; exact SN | | | | | | | | |].
    - unfold eproj, ezap, zb. destruct t; reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold zb in *. destruct t; cbn in *. constructor; cbn; assumption.
    - exact Bv.
    - exact Bb.
    - lia.
    - unfold zb. destruct t; cbn in *. lia.
    - intros _. unfold zb. destruct t; cbn in *. exact Po0.
    - unfold zb. destruct t; cbn in *. intros X; exfalso; exact (X Po0).
    - unfold zb. destruct t; cbn in *. intros [X|X]; contradiction.
  Qed.

  (** a status write from one header status to another is invisible under [hn] *)
  Lemma hn_status_hdr : forall s v, hdr4 (ds_status s) = true -> hdr4 v = true -> hn (set_status s v) = hn s.
  Proof.
    intros s v H V. rewrite (hn_hdr s H), (hn_hdr (set_status s v)) by (destruct s; exact V).
    unfold zb, sg. destruct s; reflexivity.
  Qed.

  (** set_gzindex is invisible under [hn] *)
  Lemma hn_gzindex : forall s v, hn (set_gzindex s v) = set_gzindex (hn s) v.
  Proof.
    intros s v. apply (hn_op (fun t => set_gzindex t v)); [intros; apply sg_gzindex | intros; apply zb_gzindex | ..];
      destruct s; reflexivity.
  Qed.

  (** DI does not read gzindex *)
  Lemma dcore_gzi : forall t v, dc t -> dc (set_gzindex t v).
  Proof.
    intros t v [C I CL Ews Ehs Epbl]. constructor; try (destruct t; assumption).
    - destruct C; constructor; destruct t; assumption.
    - destruct I; constructor; destruct t; try assumption.
      all: first [ match goal with H : cty _ |- cty _ => destruct H; constructor; assumption end
                 | match goal with H : exists _, _ |- exists _, _ =>
                     destruct H as (sy & Dy & Cv); exists sy; split; [destruct Dy; constructor; assumption | exact Cv] end ].
    - destruct CL; constructor; destruct t; assumption.
  Qed.
End G.
