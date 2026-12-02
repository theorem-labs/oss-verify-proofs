(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 8: f2 (the last-flush
   update, the pending flush, its early returns) keeps ZdDeflInvG7U's DIGc. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr2 DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG7U.
Import ListNotations.
Local Open Scope Z_scope.

Section G8.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  Definition F2G (o : f2_out) : Prop :=
    match o with
    | F2Ret a rc => DIGc a /\ (rc = Z_OK \/ rc = Z_BUF_ERROR) /\ (rc = Z_OK -> cs_avail_out (ds_strm a) = 0)
    | F2Hdr a => DIGc a /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ ds_status a <> FINISH_STATE
    | F2Fin a => DIGc a /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ ds_status a = FINISH_STATE
                 /\ cs_avail_in (ds_strm a) = 0
    end.

  Lemma DIGc_err : forall s e, DIGc s -> DIGc (fst (err_return s e)).
  Proof. intros s e H. unfold err_return. cbn [fst]. apply DIGc_msg. exact H. Qed.

  Lemma DIGc_po0 : forall s, DIGc s -> ds_pending s = 0 -> ds_pending_out s = 0.
  Proof.
    intros s (D & _) P. pose proof (di_po0 _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as X.
    pose proof (hn_fields s) as (Fp & Fo & _). rewrite Fp, Fo in X. exact (X P).
  Qed.

  (** the tail of f2: the FINISH checks on a drained state *)
  Lemma f2_cont : forall t, DIGc t -> ds_pending t = 0 -> ds_pending_out t = 0 ->
    F2G (if (ds_status t =? FINISH_STATE) && negb (cs_avail_in (ds_strm t) =? 0)
         then let '(s, rc) := err_return t Z_BUF_ERROR in F2Ret s rc
         else if ds_status t =? FINISH_STATE then F2Fin t else F2Hdr t).
  Proof.
    intros t H P Po.
    destruct (Z.eqb_spec (ds_status t) FINISH_STATE) as [F | F]; cbn [andb].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm t) ) 0) as [A | A]; cbn [negb].
      + cbn [F2G]. split; [exact H|]. repeat split; assumption.
      + cbn [F2G]. split; [exact (DIGc_err t _ H)|]. split; [right; reflexivity | intros X; discriminate X].
    - cbn [F2G]. split; [exact H|]. repeat split; assumption.
  Qed.

  Lemma DIGc_f2 : forall s f, DIGc s -> 0 <= f <= 5 -> cs_avail_out (ds_strm s) <> 0 -> F2G (f2_spec s f).
  Proof.
    intros s f H F A. unfold f2_spec. cbv zeta.
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) H) as H1.
    set (s1 := set_last_flush s f) in *.
    destruct (Z.eqb_spec (ds_pending s1) 0) as [P | P]; cbn [negb].
    - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK f <=? RANK (ds_last_flush s)) && negb (f =? Z_FINISH)).
      + unfold err_return. cbn [F2G]. split; [apply DIGc_msg; exact H1|]. split; [right; reflexivity | intros X; discriminate X].
      + apply f2_cont; [exact H1 | exact P | exact (DIGc_po0 _ H1 P)].
    - destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL s1 H1 P) as (Hx & Ax & Px & Sx & _). cbv zeta in Hx, Ax, Px, Sx.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [A0 | A0].
      + cbn [F2G]. split; [apply DIGc_last_flush; [lia | exact Hx]|].
        split; [left; reflexivity | intros _; destruct (flush_pending s1); exact A0].
      + destruct (Ax A0) as (P0 & Po0). apply f2_cont; assumption.
  Qed.
End G8.
