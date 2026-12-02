(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 10: the whole front
   (ZdDeqEarlyU.front_spec_g: f1's checks, f2, the header pass, blocks_or_idle) keeps ZdDeflInvG7U's DIGc. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG8U
  ZdDeflInvG9U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp_gzhead : forall s, ds_gzhead (flush_pending s) = ds_gzhead s.
Proof.
  intros s. destruct s. unfold flush_pending, tr_flush_bits, bi_flush, put_short, put_byte. cbn.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

(** f2 keeps the status, wrap and the record pointer *)
Lemma f2_keep : forall s f, let k a := ds_status a = ds_status s /\ ds_wrap a = ds_wrap s /\ ds_gzhead a = ds_gzhead s in
  match f2_spec s f with F2Ret a _ => k a | F2Hdr a => k a | F2Fin a => k a end.
Proof.
  intros s f. cbv zeta. unfold f2_spec, err_return. cbv zeta.
  pose proof (fp_keep (set_last_flush s f)) as (Ks & Kw & _). pose proof (fp_gzhead (set_last_flush s f)) as Kg.
  destruct (negb (ds_pending (set_last_flush s f) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s f))) =? 0); cbv iota beta.
    + destruct (flush_pending (set_last_flush s f)); destruct s; cbn in *; repeat split; assumption.
    + destruct ((ds_status (flush_pending (set_last_flush s f)) =? FINISH_STATE)
                && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s f))) =? 0)); [|destruct (_ =? FINISH_STATE)];
        destruct (flush_pending (set_last_flush s f)); destruct s; cbn in *; repeat split; assumption.
  - destruct (_ && _ && _); cbv iota beta; [destruct s; repeat split|].
    destruct ((ds_status (set_last_flush s f) =? FINISH_STATE) && negb (cs_avail_in (ds_strm (set_last_flush s f)) =? 0));
      [|destruct (_ =? FINISH_STATE)]; destruct s; repeat split.
Qed.

Section G10.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation F2G := (F2G ws hs PBL ILEN OCAP tot0).
  Local Notation F3G := (F3G ws hs PBL ILEN OCAP tot0).

  Definition FRG (f : Z) (o : front_out) : Prop :=
    match o with
    | FrontRet a rc => DIGc a /\ (rc = Z_OK \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR)
    | FrontBlocks a => DIGc a /\ ds_status a = BUSY_STATE /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= f <= 5
                       /\ blocks_cond a f = true
    | FrontIdle a => DIGc a /\ ds_status a = FINISH_STATE /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= f <= 5
    end.

  (** the lookahead at FINISH_STATE is 0 *)
  Lemma DIGc_finlook : forall a, DIGc a -> ds_status a = FINISH_STATE -> ds_lookahead a = 0.
  Proof.
    intros a (D & _) F. assert (S2 : ds_status (hn a) = FINISH_STATE) by (rewrite hn_status, F; reflexivity).
    destruct (di_finlook _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as (L & _).
    replace (ds_lookahead (hn a)) with (ds_lookahead a) in L by (unfold hn, ZdDeflInvGU.hs; destruct (hz a); unfold zb, sg; destruct a; reflexivity).
    exact L.
  Qed.

  Lemma DIGc_front : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    FRG f (ZdDeqEarlyU.front_spec_g gzh s f).
  Proof.
    intros gzh s f BY Hs G W. unfold ZdDeqEarlyU.front_spec_g, f1_spec.
    pose proof (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs) as CK. rewrite CK. cbn [orb].
    destruct (Z.ltb_spec Z_BLOCK f) as [F5 | F5]; cbn [orb]; [cbn [FRG]; split; [exact Hs | right; right; reflexivity]|].
    destruct (Z.ltb_spec f 0) as [F0 | F0]; cbn [orb]; [cbn [FRG]; split; [exact Hs | right; right; reflexivity]|].
    destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:FF.
    { cbn [FRG]. split; [apply DIGc_err; exact Hs | right; right; reflexivity]. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0].
    { cbn [FRG]. split; [apply DIGc_err; exact Hs | right; left; reflexivity]. }
    unfold Z_BLOCK in F5.
    pose proof (DIGc_f2 ws hs PBL ILEN OCAP tot0 HPBL s f Hs ltac:(lia) A0) as R2.
    pose proof (f2_keep s f) as K2. cbv zeta in K2.
    destruct (f2_spec s f) as [a rc | a | a].
    - destruct R2 as (Ha & Rc & _). cbn [FRG]. split; [exact Ha | tauto].
    - (* the header pass *)
      destruct R2 as (Ha & Pa & Poa & Na). destruct K2 as (Ks & Kw & Kg).
      pose proof (DIGc_f3g ws hs PBL ILEN OCAP tot0 HPBL gzh a BY Ha Pa Poa Na ltac:(rewrite Kg; exact G)
                    ltac:(rewrite Kw; apply W; rewrite <- Ks; exact Na)) as R3.
      destruct (ZdDeqEarlyU.f3g_spec gzh a) as [t [rc|]]; destruct R3 as (Ht & R).
      + destruct R as (-> & _). cbn [FRG]. split; [exact Ht | left; reflexivity].
      + destruct R as (St & Pt & Pot). unfold blocks_or_idle.
        destruct (blocks_cond t f) eqn:BC.
        * cbn [FRG]. split; [exact Ht|]. repeat split; try assumption; lia.
        * destruct (Z.eqb_spec f Z_NO_FLUSH) as [FN | FN].
          -- cbn [FRG]. split; [exact Ht | left; reflexivity].
          -- exfalso. unfold blocks_cond in BC. rewrite St in BC.
             apply orb_false_iff in BC as [_ BC]. apply andb_false_iff in BC as [BC | BC].
             ++ apply negb_false_iff, Z.eqb_eq in BC. exact (FN BC).
             ++ discriminate BC.
    - (* FINISH_STATE, drained, no input *)
      destruct R2 as (Ha & Pa & Poa & Fa & Ia). unfold blocks_or_idle.
      replace (blocks_cond a f) with false.
      + destruct (f =? Z_NO_FLUSH); cbn [FRG]; [split; [exact Ha | left; reflexivity]|].
        split; [exact Ha|]. repeat split; assumption || lia.
      + unfold blocks_cond. rewrite Ia, (DIGc_finlook a Ha Fa), Fa. cbn. destruct (f =? Z_NO_FLUSH); reflexivity.
  Qed.
End G10.
