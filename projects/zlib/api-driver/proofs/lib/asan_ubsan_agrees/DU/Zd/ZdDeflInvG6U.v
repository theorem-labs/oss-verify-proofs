(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 6: GZIP_STATE with a
   header record (       's DeflateDeqGz.gzip_header_g_eq form: the adler reset, the 10 / 12 record bytes, the optional
   header CRC, gzindex 0, EXTRA_STATE), run on the BUSY-normalized state as DeflInvCore's gzip_inv does; and the
   EXTRA -> NAME -> COMMENT -> HCRC chain (ZdDeqEarlyU.from_extra) into ZdDeflInvG5U's HRH. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz FillWinModel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG4U ZdDeflInvG5U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma puts_fold : forall l s, DeflateDeqCore.puts s l = fold_left put_byte l s.
Proof. induction l as [|c l IH]; intros s; [reflexivity | cbn; apply IH]. Qed.

Lemma sg_puts : forall v g l s, DeflateDeqCore.puts (sg v g s) l = sg v g (DeflateDeqCore.puts s l).
Proof. intros v g l. induction l as [|c l IH]; intros s; [reflexivity | cbn; rewrite sg_put_byte; apply IH]. Qed.

Lemma puts_keep : forall l u, let x := DeflateDeqCore.puts u l in
  ds_wrap x = ds_wrap u /\ ds_sym_next x = ds_sym_next u /\ ds_bi_valid x = ds_bi_valid u /\ ds_bi_buf x = ds_bi_buf u
  /\ ds_pending_out x = ds_pending_out u /\ ds_status x = ds_status u.
Proof.
  induction l as [|c l IH]; intros u; cbn [DeflateDeqCore.puts]; [repeat split|].
  destruct (IH (put_byte u c)) as (A & B & C & E & F & G). destruct u; cbn in *. repeat split; assumption.
Qed.

Lemma sg_hcrc0 : forall v g gzh s, DeflateDeqGz.hcrc0 gzh (sg v g s) = sg v g (DeflateDeqGz.hcrc0 gzh s).
Proof. intros v g gzh s. unfold DeflateDeqGz.hcrc0. destruct (negb _); [apply sg_crc_pending | reflexivity]. Qed.

Section G6.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation HI := (HI ws hs PBL ILEN OCAP tot0).
  Local Notation HR := (HR ws hs PBL ILEN OCAP tot0).
  Local Notation HRH := (HRH ws hs PBL ILEN OCAP tot0).

  (** the optional header CRC over the whole pending (wrap 2) *)
  Lemma dc_hcrc0 : forall gzh y, dc y -> ds_wrap y = 2 -> dc (DeflateDeqGz.hcrc0 gzh y).
  Proof.
    intros gzh y D W. unfold DeflateDeqGz.hcrc0. destruct (negb _); [|exact D].
    unfold crc_pending. apply dcore_set_adler; [exact D | | intros X; rewrite W in X; discriminate | intros _].
    all: pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & Lb & Pp & Po & Pop & Bvr & _).
    all: pose proof (ct_pb _ (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D))) as U.
    all: apply crc32_upd_range; intros b Hb; refine (proj1 (Forall_forall _ _) (u8a_slice _ _ _ U _) b Hb); intros _; lia.
  Qed.

  Lemma gzip_g_HI : forall gzh s, ds_gzhead s <> 0 -> ds_status s = GZIP_STATE -> dc (hn s) -> ds_pending s = 0 ->
    ds_pending_out s = 0 -> ds_sym_next s = 0 -> 0 <= ds_bi_valid s < 8 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
    let r := deflate_gzip_header_g gzh s in
    snd r = None /\ HI (fst r) /\ ds_pending_out (fst r) = 0 /\ ds_status (fst r) = EXTRA_STATE.
  Proof.
    intros gzh s G St D P0 Po0 SN B BB. cbv zeta. rewrite (DeflateDeqGz.gzip_header_g_eq gzh s G). cbn [fst snd].
    set (t0 := set_strm s (cset_adler (ds_strm s) crc32_init)).
    pose proof (puts_keep (DeflateDeqGz.gzg_bytes gzh s) t0) as (K1w & K1s & K1b & K1bb & K1o & K1st).
    cbv zeta in K1w, K1s, K1b, K1bb, K1o, K1st.
    set (t1 := DeflateDeqCore.puts t0 (DeflateDeqGz.gzg_bytes gzh s)) in *.
    assert (Hn : hn s = sg GZIP_STATE 0 s).
    { unfold hn, hz, ZdDeflInvGU.hs. rewrite St, P0. reflexivity. }
    rewrite Hn in D.
    assert (Wr : ds_wrap s = 2).
    { pose proof (di_gz _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as X. rewrite sg_status in X. rewrite sg_wrap_get in X. exact (X eq_refl). }
    (* BUSY first, as gzip_inv *)
    assert (D0 : dc (sg BUSY_STATE 0 s)).
    { replace (sg BUSY_STATE 0 s) with (set_status (sg GZIP_STATE 0 s) BUSY_STATE) by (unfold sg; destruct s; reflexivity).
      apply dcore_set_status; [exact D | left; split; [reflexivity | rewrite sg_wrap_get; lia]]. }
    assert (D1 : dc (sg BUSY_STATE 0 t0)).
    { unfold t0. rewrite <- sg_strm. replace (ds_strm s) with (ds_strm (sg BUSY_STATE 0 s)) by apply sg_strm_get.
      apply dcore_set_adler; [exact D0 | unfold crc32_init; lia | rewrite sg_wrap_get; intros X; rewrite Wr in X; discriminate
                             | intros _; unfold crc32_init; lia]. }
    assert (D2 : dc (sg BUSY_STATE 0 t1)).
    { unfold t1. rewrite <- sg_puts, puts_fold.
      pose proof (DeflateDeqGz.zlength_gzg_bytes gzh s) as ZL.
      pose proof (zlength_nonneg (DeflateDeqGz.gzg_bytes gzh s)) as ZL0.
      eapply dcore_put_bytes; [exact HPBL | exact D1 | | | |];
        unfold t0, sg; destruct s; cbn in *; first [lia | (unfold BUSY_STATE, INIT_STATE, GZIP_STATE; lia)]. }

    assert (K0 : ds_wrap t0 = ds_wrap s /\ ds_sym_next t0 = ds_sym_next s /\ ds_bi_valid t0 = ds_bi_valid s
                 /\ ds_bi_buf t0 = ds_bi_buf s /\ ds_pending_out t0 = ds_pending_out s) by (unfold t0; destruct s; repeat split).
    destruct K0 as (K0w & K0s & K0b & K0bb & K0o).
    assert (K2 : forall y, let z := set_status (set_gzindex (DeflateDeqGz.hcrc0 gzh y) 0) EXTRA_STATE in
                 ds_wrap z = ds_wrap y /\ ds_sym_next z = ds_sym_next y /\ ds_bi_valid z = ds_bi_valid y
                 /\ ds_bi_buf z = ds_bi_buf y /\ ds_pending_out z = ds_pending_out y /\ ds_status z = EXTRA_STATE)
      by (intros y; unfold DeflateDeqGz.hcrc0, crc_pending; destruct (negb _); destruct y; repeat split).
    destruct (K2 t1) as (K2w & K2s & K2b & K2bb & K2o & K2st). cbv zeta in K2w, K2s, K2b, K2bb, K2o, K2st.
    set (fin := set_status (set_gzindex (DeflateDeqGz.hcrc0 gzh t1) 0) EXTRA_STATE) in *.
    split; [reflexivity|].
    split; [| split; [congruence | exact K2st]].
    assert (Hf : hdr4 (ds_status fin) = true) by (rewrite K2st; reflexivity).
    split; [exact Hf|].
    split.
    - rewrite (hn_hdr fin Hf).
      replace (sg BUSY_STATE 0 fin) with (set_gzindex (DeflateDeqGz.hcrc0 gzh (sg BUSY_STATE 0 t1)) 0)
        by (unfold fin; rewrite sg_hcrc0, sg_gzindex; unfold sg; destruct (DeflateDeqGz.hcrc0 gzh t1); reflexivity).
      apply G_zb; [exact HPBL | | | |].
      + apply dcore_gzi. apply dc_hcrc0; [exact D2 | rewrite sg_wrap_get; congruence].
      + unfold DeflateDeqGz.hcrc0, crc_pending. destruct (negb _); unfold sg; destruct t1; cbn in *; congruence.
      + unfold DeflateDeqGz.hcrc0, crc_pending. destruct (negb _); unfold sg; destruct t1; discriminate.
      + unfold DeflateDeqGz.hcrc0, crc_pending. destruct (negb _); unfold sg; destruct t1; discriminate.
    - split; [congruence|]. split; [rewrite K2b, K1b, K0b; lia|]. split; [congruence|].
      rewrite K2b, K2bb, K1b, K1bb, K0b, K0bb. split; [lia | exact BB].
  Qed.

  (** the EXTRA -> NAME -> COMMENT -> HCRC chain, entered at any of the four *)
  Lemma HR_HRH : forall st t rc, HR st (t, Some rc) -> HRH (t, Some rc).
  Proof.
    intros st t rc (Ht & R & A). destruct (HI_HRH ws hs PBL ILEN OCAP tot0 _ Ht) as (D & SN & B & B0 & BB & W).
    cbn [HRH]. split; [exact D|]. split; [exact SN|]. split; [exact B|]. split; [exact B0|]. split; [exact BB|].
    split; [exact W|]. split; [exact R|]. split; [exact A | left; exact (proj1 Ht)].
  Qed.

  Lemma from_comment_HRH : forall gzh s, HI s -> (ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE) ->
    ds_pending_out s = 0 -> HRH (ZdDeqEarlyU.from_comment gzh s).
  Proof.
    intros gzh s Hs St P0. unfold ZdDeqEarlyU.from_comment. destruct St as [St | St].
    - pose proof (comment_state_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s Hs St P0) as R.
      destruct (deflate_comment_state gzh s) as [t [rc|]].
      + exact (HR_HRH _ _ _ R).
      + destruct R as (H1 & P1 & S1). apply hcrc_state_HRH; assumption.
    - rewrite (ZdDeqEarlyU.comment_other gzh s) by (rewrite St; discriminate). apply hcrc_state_HRH; assumption.
  Qed.

  Lemma from_name_HRH : forall gzh s, HI s ->
    (ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE) ->
    ds_pending_out s = 0 -> HRH (ZdDeqEarlyU.from_name gzh s).
  Proof.
    intros gzh s Hs St P0. unfold ZdDeqEarlyU.from_name. destruct St as [St | St].
    - pose proof (name_state_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s Hs St P0) as R.
      destruct (deflate_name_state gzh s) as [t [rc|]].
      + exact (HR_HRH _ _ _ R).
      + destruct R as (H1 & P1 & S1). apply from_comment_HRH; [exact H1 | left; exact S1 | exact P1].
    - rewrite (ZdDeqEarlyU.name_other gzh s) by (destruct St as [St|St]; rewrite St; discriminate).
      apply from_comment_HRH; assumption.
  Qed.

  Lemma from_extra_HRH : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) -> HI s ->
    ds_pending_out s = 0 -> HRH (ZdDeqEarlyU.from_extra gzh s).
  Proof.
    intros gzh s BY Hs P0. unfold ZdDeqEarlyU.from_extra.
    assert (St : ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE
                 \/ ds_status s = HCRC_STATE).
    { pose proof (proj1 Hs) as H. unfold hdr4 in H. repeat rewrite orb_true_iff in H. rewrite !Z.eqb_eq in H. tauto. }
    destruct St as [St | St].
    - pose proof (extra_state_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s BY Hs St P0) as R.
      destruct (deflate_extra_state gzh s) as [t [rc|]].
      + exact (HR_HRH _ _ _ R).
      + destruct R as (H1 & P1 & S1). apply from_name_HRH; [exact H1 | left; exact S1 | exact P1].
    - rewrite (ZdDeqEarlyU.extra_other gzh s) by (destruct St as [St|[St|St]]; rewrite St; discriminate).
      apply from_name_HRH; assumption.
  Qed.
End G6.
