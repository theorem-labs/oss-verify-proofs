(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 9: the header pass
   (ZdDeqEarlyU.f3g_spec) and the whole front (ZdDeqEarlyU.front_spec_g) keep ZdDeflInvG7U's DIGc. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG5U ZdDeflInvG6U
  ZdDeflInvG7U ZdDeflInvG8U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma status_cases : forall s, deflateStateCheck s = false ->
  ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ hdr4 (ds_status s) = true \/ ds_status s = BUSY_STATE
  \/ ds_status s = FINISH_STATE.
Proof.
  intros s C. unfold deflateStateCheck in C. apply negb_false_iff in C. repeat rewrite orb_true_iff in C.
  unfold hdr4. rewrite !Z.eqb_eq in C. rewrite !orb_true_iff, !Z.eqb_eq. tauto.
Qed.

Lemma f3g_gz : forall gzh s, ds_status s = GZIP_STATE ->
  ZdDeqEarlyU.f3g_spec gzh s =
    match deflate_gzip_header_g gzh s with
    | (t, Some rc) => (t, Some rc)
    | (t, None) => ZdDeqEarlyU.from_extra gzh t
    end.
Proof.
  intros gzh s St. unfold ZdDeqEarlyU.f3g_spec.
  assert (E1 : (ds_status s =? INIT_STATE) = false) by (rewrite St; reflexivity).
  assert (E2 : (ds_status s =? GZIP_STATE) = true) by (rewrite St; reflexivity).
  rewrite E1. cbn [andb]. cbv iota beta zeta. rewrite E1. cbv iota beta zeta. rewrite E2. cbv iota beta zeta.
  destruct (deflate_gzip_header_g gzh s) as [t [rc|]]; reflexivity.
Qed.

Section G9.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation HRH := (HRH ws hs PBL ILEN OCAP tot0).

  Definition F3G (r : deflate_state * option Z) : Prop :=
    let '(t, o) := r in
    DIGc t /\ match o with
              | Some rc => rc = Z_OK /\ cs_avail_out (ds_strm t) = 0
              | None => ds_status t = BUSY_STATE /\ ds_pending t = 0 /\ ds_pending_out t = 0
              end.

  Lemma HRH_F3G : forall r, HRH r -> F3G r.
  Proof.
    intros [t o] (D & SN & B & B0 & BB & W & R). cbn [F3G].
    split; [| destruct o; [destruct R as (R1 & R2 & _); split; assumption | exact R]].
    split; [exact D|]. split; [lia|]. split; [exact BB|]. split; [intros _; split; [exact B | split; assumption] | intros _; exact B].
  Qed.

  Lemma DIGc_HI : forall s, DIGc s -> hdr4 (ds_status s) = true -> ZdDeflInvG3U.HI ws hs PBL ILEN OCAP tot0 s.
  Proof.
    intros s (D & B & BB & HH & GZ) H. destruct (HH H) as (B8 & SN & W).
    split; [exact H|]. split; [exact D|]. split; [exact SN|]. split; [exact B8|]. split; [exact W|]. split; [lia | exact BB].
  Qed.

  Lemma DIGc_check : forall s, DIGc s -> deflateStateCheck s = false.
  Proof. intros s (D & _). rewrite <- check_hn. exact (cf_check _ (co_cfg _ _ _ _ _ _ _ D)). Qed.

  Lemma DIGc_f3g : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_pending s = 0 -> ds_pending_out s = 0 -> ds_status s <> FINISH_STATE -> ds_gzhead s <> 0 ->
    ds_wrap s = 2 -> F3G (ZdDeqEarlyU.f3g_spec gzh s).
  Proof.
    intros gzh s BY Hs P0 Po0 NF G W. pose proof Hs as (D & B & BB & HH & GZ).
    destruct (status_cases s (DIGc_check s Hs)) as [St | [St | [St | [St | St]]]].
    - (* INIT_STATE: excluded at wrap 2 *)
      exfalso. assert (S2 : ds_status (hn s) = INIT_STATE) by (rewrite hn_status, St; reflexivity).
      pose proof (hn_fields s) as (_ & _ & _ & _ & Fw & _).
      pose proof (di_initw _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as X. rewrite Fw in X. lia.
    - (* GZIP_STATE with a record *)
      rewrite (f3g_gz gzh s St).
      assert (S2 : ds_status (hn s) = GZIP_STATE) by (rewrite hn_status, St; reflexivity).
      pose proof (hn_fields s) as (_ & _ & Fs & _).
      destruct (di_init _ _ _ _ (co_inv _ _ _ _ _ _ _ D) (or_intror S2)) as (_ & _ & SN). rewrite Fs in SN.
      destruct (gzip_g_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s G St D P0 Po0 SN ltac:(split; [lia | exact (GZ St)]) BB)
        as (R1 & R2 & R3 & R4).
      destruct (deflate_gzip_header_g gzh s) as [t o]. cbn [fst snd] in *. subst o. cbv iota beta.
      apply HRH_F3G. exact (from_extra_HRH ws hs PBL ILEN OCAP tot0 HPBL gzh t BY R2 R3).
    - (* a header status: straight to the chain *)
      unfold ZdDeqEarlyU.f3g_spec.
      assert (NI : (ds_status s =? INIT_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      assert (NG : (ds_status s =? GZIP_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      rewrite NI. cbn [andb]. cbv iota beta zeta. rewrite NI. cbv iota beta zeta. rewrite NG. cbv iota beta zeta.
      apply HRH_F3G. apply from_extra_HRH; [exact HPBL | exact BY | exact (DIGc_HI s Hs St) | exact Po0].
    - (* BUSY_STATE: nothing to write *)
      rewrite (ZdDeqEarlyU.f3g_other gzh s) by (rewrite St; discriminate).
      cbn [F3G]. split; [exact Hs|]. split; [exact St|]. split; assumption.
    - exfalso. exact (NF St).
  Qed.
End G9.
