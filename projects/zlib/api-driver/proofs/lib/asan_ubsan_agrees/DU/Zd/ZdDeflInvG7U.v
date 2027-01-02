(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 7: DIGc, the in-call form
   of FG's state premise (dcore of the normalized state, the held bits' bounds, the header facts), across the front's
   ops: set_last_flush, the message write, flush_pending in any status. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hst_other_of_hdr4 : forall st, hdr4 st = false -> hst st = st.
Proof. intros st H. unfold hst. unfold hdr4 in H. rewrite H. reflexivity. Qed.

Section G7.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** the in-call invariant *)
  Definition DIGc (s : deflate_state) : Prop :=
    dc (hn s) /\ 0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16
    /\ (hdr4 (ds_status s) = true -> ds_bi_valid s < 8 /\ ds_sym_next s = 0 /\ ds_wrap s = 2)
    /\ (ds_status s = GZIP_STATE -> ds_bi_valid s < 8).

  (** hz s means fewer than 8 held bits *)
  Lemma hz_bits : forall s, DIGc s -> hz s = true -> ds_bi_valid s < 8.
  Proof.
    intros s (_ & _ & _ & HH & _) Z. unfold hz in Z. apply orb_true_iff in Z as [Z|Z].
    - exact (proj1 (HH Z)).
    - apply andb_true_iff in Z as [Z _]. apply andb_true_iff in Z as [_ Z]. apply Z.ltb_lt. exact Z.
  Qed.

  (** an op that keeps the status, the pending count and the bits, and keeps dcore *)
  Lemma DIGc_op : forall (op : deflate_state -> deflate_state) s,
    (forall v g t, op (sg v g t) = sg v g (op t)) -> (forall t, op (zb t) = zb (op t)) ->
    ds_status (op s) = ds_status s -> ds_pending (op s) = ds_pending s -> ds_bi_valid (op s) = ds_bi_valid s ->
    ds_bi_buf (op s) = ds_bi_buf s -> ds_sym_next (op s) = ds_sym_next s -> ds_wrap (op s) = ds_wrap s ->
    (dc (hn s) -> dc (op (hn s))) -> DIGc s -> DIGc (op s).
  Proof.
    intros op s Hsg Hzb Es Ep Eb Ebb Esn Ew Hdc (D & B & BB & HH & GZ).
    split; [rewrite (hn_op op s Hsg Hzb Es Ep Eb); apply Hdc; exact D|].
    rewrite Es, Eb, Ebb, Esn, Ew. split; [exact B|]. split; [exact BB|]. split; [exact HH | exact GZ].
  Qed.

  Lemma DIGc_last_flush : forall s v, -2 <= v <= 5 -> DIGc s -> DIGc (set_last_flush s v).
  Proof.
    intros s v V. apply (DIGc_op (fun t => set_last_flush t v)); [intros; apply sg_last_flush | intros; apply zb_last_flush
      | destruct s; reflexivity .. | intros D; apply dcore_set_last_flush; [exact D | exact V]].
  Qed.

  Lemma DIGc_msg : forall s m, DIGc s -> DIGc (set_strm s (cset_msg (ds_strm s) m)).
  Proof.
    intros s m. apply (DIGc_op (fun t => set_strm t (cset_msg (ds_strm s) m))); [intros; apply sg_strm | intros; apply zb_strm
      | destruct s; reflexivity .. |].
    intros D. rewrite <- (hn_strm s). apply dcore_msg. exact D.
  Qed.

  (** the normalization's fields *)
  Lemma hn_fields : forall s, ds_pending (hn s) = ds_pending s /\ ds_pending_out (hn s) = ds_pending_out s
    /\ ds_sym_next (hn s) = ds_sym_next s /\ ds_strm (hn s) = ds_strm s /\ ds_wrap (hn s) = ds_wrap s
    /\ ds_pending_buf_size (hn s) = ds_pending_buf_size s.
  Proof. intros s. unfold hn, ZdDeflInvGU.hs. destruct (hz s); unfold zb, sg; destruct s; repeat split. Qed.

  (** hz across a flush that keeps the status and the bits *)
  Lemma hz_drain : forall s t, hz s = true -> hdr4 (ds_status s) = false -> ds_status t = ds_status s ->
    ds_bi_valid t = ds_bi_valid s -> hz t = false -> ds_pending t = 0.
  Proof.
    intros s t Z H Es Eb Z'. unfold hz in *. rewrite Es, Eb in Z'. rewrite H in Z, Z'. cbn [orb] in Z, Z'.
    destruct (ds_bi_valid s <? 8); [| rewrite andb_false_r in Z; cbn in Z; discriminate].
    destruct (negb ((ds_status s =? INIT_STATE) || (ds_status s =? GZIP_STATE))); [| rewrite andb_false_r in Z; discriminate].
    rewrite !andb_true_r in Z'. apply negb_false_iff, Z.eqb_eq in Z'. exact Z'.
  Qed.

  Lemma hz_notinit : forall t, hz t = true -> hdr4 (ds_status t) = false ->
    ds_status t <> INIT_STATE /\ ds_status t <> GZIP_STATE.
  Proof.
    intros t Z H. unfold hz in Z. rewrite H in Z. cbn [orb] in Z. apply andb_true_iff in Z as [_ Z].
    apply negb_true_iff, orb_false_iff in Z as [Z1 Z2]. apply Z.eqb_neq in Z1, Z2. split; assumption.
  Qed.

  (** the flush's facts on a normalized state, read back on the state *)
  Lemma fp_norm : forall v t, let u := sg v 0 t in
    ds_pending u = ds_pending t /\ ds_pending_out u = ds_pending_out t /\ ds_strm u = ds_strm t
    /\ ds_sym_next u = ds_sym_next t /\ ds_bi_valid u = ds_bi_valid t /\ ds_bi_buf u = ds_bi_buf t
    /\ ds_pending (zb u) = ds_pending t /\ ds_pending_out (zb u) = ds_pending_out t /\ ds_strm (zb u) = ds_strm t
    /\ ds_sym_next (zb u) = ds_sym_next t.
  Proof. intros v t. unfold zb, sg. destruct t; repeat split. Qed.

  (** flush_pending in any status, with bytes pending *)
  Lemma DIGc_flush : forall s, DIGc s -> ds_pending s <> 0 ->
    let x := flush_pending s in
    DIGc x /\ (cs_avail_out (ds_strm x) <> 0 -> ds_pending x = 0 /\ ds_pending_out x = 0)
    /\ (ds_pending x = 0 -> ds_pending_out x = 0) /\ ds_status x = ds_status s
    /\ cs_avail_in (ds_strm x) = cs_avail_in (ds_strm s) /\ cs_avail_out (ds_strm x) <= cs_avail_out (ds_strm s).
  Proof.
    intros s Hs P. cbv zeta. pose proof Hs as (D & B & BB & HH & GZ).
    pose proof (hn_fields s) as (Fp & Fo & Fs & Fm & Fw & Fz).
    assert (SN : ds_sym_next s = 0).
    { pose proof (di_pendsym _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as X. rewrite Fp, Fs in X. exact (X P). }
    pose proof (fp_keep s) as (Ks & Kw & _ & Ksn & _ & _).
    set (x := flush_pending s) in *.
    set (h := hst (ds_status s)).
    assert (Hx : ZdDeflInvGU.hs x = sg h 0 x) by (unfold ZdDeflInvGU.hs; rewrite Ks; reflexivity).
    assert (Hs0 : ZdDeflInvGU.hs s = sg h 0 s) by reflexivity.
    pose proof (fp_norm h x) as (Np & No & Nm & Ns & Nb & Nbb & Zp & Zo & Zm & Zs). cbv zeta in *.
    destruct (hz s) eqn:Z.
    - (* bits cleared under hn: fewer than 8, bi_flush writes nothing *)
      assert (B8 : ds_bi_valid s < 8) by exact (hz_bits s Hs Z).
      assert (Fb : ds_bi_valid x = ds_bi_valid s /\ ds_bi_buf x = ds_bi_buf s).
      { unfold x, flush_pending, tr_flush_bits. rewrite (bi_flush_small s B8). cbv zeta. destruct s; cbn.
        repeat match goal with |- context [if ?b then _ else _] => destruct b end; split; reflexivity. }
      destruct Fb as (Fb & Fbb).
      assert (E : flush_pending (hn s) = zb (sg h 0 x)).
      { unfold hn. rewrite Z, Hs0. rewrite zb_flush_pending by (rewrite sg_bi_valid_get; exact B8).
        rewrite sg_flush_pending. reflexivity. }
      pose proof (dcore_fp_any ws hs PBL ILEN OCAP tot0 HPBL _ D ltac:(rewrite Fs; exact SN)) as FP. cbv zeta in FP.
      rewrite E in FP. destruct FP as (D' & A & PO & _ & _ & SN' & _ & _ & _ & _ & Ai & Ao & _).
      rewrite Zp, Zo, Zm in *. rewrite Zs in SN'. rewrite Fm in Ai, Ao.
      split; [| split; [exact A | split; [exact PO | split; [exact Ks | split; [exact Ai | exact Ao]]]]].
      split.
      + unfold hn. rewrite Hx. destruct (hz x) eqn:Z'; [exact D'|].
        destruct (hdr4 (ds_status s)) eqn:H4.
        { exfalso. unfold hz in Z'. rewrite Ks, H4 in Z'. discriminate. }
        pose proof (hz_drain s x Z H4 Ks Fb Z') as P0.
        apply (G_unzb ws hs PBL ILEN OCAP tot0 HPBL); [exact D' | rewrite Ns; exact SN' | rewrite Nb, Fb; lia
          | rewrite Nbb, Fbb; exact BB | rewrite Np; exact P0 | rewrite No; exact (PO P0)
          | rewrite sg_status; unfold h; rewrite (hst_other_of_hdr4 _ H4); exact (proj1 (hz_notinit s Z H4))
          | rewrite sg_status; unfold h; rewrite (hst_other_of_hdr4 _ H4); exact (proj2 (hz_notinit s Z H4))].
      + rewrite Fb, Fbb, Ks, Ksn, Kw. split; [lia|]. split; [exact BB|]. split; [exact HH | exact GZ].
    - (* real bits under hn *)
      assert (E : flush_pending (hn s) = sg h 0 x) by (unfold hn; rewrite Z, Hs0; apply sg_flush_pending).
      pose proof (dcore_fp_any ws hs PBL ILEN OCAP tot0 HPBL _ D ltac:(rewrite Fs; exact SN)) as FP. cbv zeta in FP.
      rewrite E in FP. destruct FP as (D' & A & PO & _ & _ & SN' & _ & _ & _ & _ & Ai & Ao & Bv').
      rewrite Np, No, Nm in *. rewrite Ns in SN'. rewrite Nb in Bv'. rewrite Fm in Ai, Ao.
      pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D') as (_ & _ & _ & _ & _ & _ & _ & _ & BB' & _).
      rewrite Nbb in BB'.
      assert (H4 : hdr4 (ds_status s) = false) by (unfold hz in Z; apply orb_false_iff in Z as [Z _]; exact Z).
      split; [| split; [exact A | split; [exact PO | split; [exact Ks | split; [exact Ai | exact Ao]]]]].
      split.
      + unfold hn. rewrite Hx. destruct (hz x) eqn:Z'; [| exact D'].
        destruct (hz_notinit x Z' ltac:(rewrite Ks; exact H4)) as (NI & NG).
        apply (G_zb ws hs PBL ILEN OCAP tot0 HPBL); [exact D' | rewrite Ns; exact SN'
          | rewrite sg_status; unfold h; rewrite <- Ks; rewrite (hst_other_of_hdr4 _ (eq_trans (f_equal hdr4 Ks) H4)); exact NI
          | rewrite sg_status; unfold h; rewrite <- Ks; rewrite (hst_other_of_hdr4 _ (eq_trans (f_equal hdr4 Ks) H4)); exact NG].
      + rewrite Ks, Ksn, Kw. split; [lia|]. split; [exact BB'|].
        split; [rewrite H4; intros X; discriminate | intros _; lia].
  Qed.
End G7.
