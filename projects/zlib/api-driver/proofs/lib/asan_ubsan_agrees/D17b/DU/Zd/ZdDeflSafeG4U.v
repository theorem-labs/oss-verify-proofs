(*         (Part D, FG (C),           ): SAFEG6x's header case, part 4: the state Y the header pass leaves
   (Defl6x_G.HX) when it goes on to the blocks. From a run state with DIGc in the header case and nothing left pending
   after the front's flush, Y has DIGc, is BUSY with nothing pending, and its record-free copy set_gzhead Y 0 carries
   DeflInvCore's dcore (the block entry efl's invariants start from). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG9U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG10U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG8U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU ZdDeflInvG11U ZdHdrpU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.

Section HXE.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (** the state after the front's flush, when nothing is left pending: DIGc, the status, wrap and record pointer kept *)
  Lemma X3_DIGc0 : forall s f, DIGc s -> -2 <= f <= 5 -> ds_pending (Defl6_M_free.X3 s f) = 0 ->
    let x := Defl6_M_free.X3 s f in
    DIGc x /\ ds_pending_out x = 0 /\ ds_status x = ds_status s /\ ds_wrap x = ds_wrap s /\ ds_gzhead x = ds_gzhead s.
  Proof.
    intros s f Hs F P. cbv zeta. revert P.
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f F Hs) as H1.
    unfold Defl6_M_free.X3, Defl6_M_free.X2, Defl6_M_free.X1.
    destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota; intros P.
    - split; [exact H1|]. split; [exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P)|].
      split; [|split]; destruct s; reflexivity.
    - destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
        as (Hx & _ & Hpo & Hst & _).
      split; [exact Hx|]. split; [exact (Hpo P)|].
      split; [rewrite Hst; destruct s; reflexivity|].
      split; [rewrite (ZdHdrpU.hp_wr _ _ (hpk_flush_pending (set_last_flush s f))); destruct s; reflexivity|].
      rewrite fp_gzhead. destruct s; reflexivity.
  Qed.

  (** the header pass goes on to the blocks from a DIGc state: Y has DIGc, is BUSY, nothing pending *)
  Lemma HX_entry : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> -2 <= f <= 5 -> Defl6x_T0.hcase s -> ds_wrap s = 2 -> ds_gzhead s <> 0 ->
    ds_pending (Defl6_M_free.X3 s f) = 0 ->
    forall Y, Defl6x_G.HX gzh s f = (Y, None) ->
    DIGc Y /\ ds_status Y = BUSY_STATE /\ ds_pending Y = 0 /\ ds_pending_out Y = 0
    /\ dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0).
  Proof.
    intros gzh s f BY Hs F (HS & _) W G P Y E.
    destruct (X3_DIGc0 s f Hs F P) as (Hx & Pox & Sx & Wx & Gx).
    assert (NF : ds_status (Defl6_M_free.X3 s f) <> FINISH_STATE).
    { rewrite Sx. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
    assert (NI : ds_status (Defl6_M_free.X3 s f) <> INIT_STATE).
    { rewrite Sx. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
    pose proof (DIGc_f3g ws hs PBL ILEN OCAP tot0 HPBL gzh (Defl6_M_free.X3 s f) BY Hx P Pox NF
                  ltac:(rewrite Gx; exact G) ltac:(rewrite Wx; exact W)) as R.
    unfold Defl6x_G.HX in E.
    assert (E' : ZdDeqEarlyU.f3g_spec gzh (Defl6_M_free.X3 s f) = (Y, None)).
    { rewrite <- E. rewrite <- (Defl6x_G.f3g_hdr_x gzh _ NI). reflexivity. }
    rewrite E' in R. cbn [F3G] in R. destruct R as (HY & SY & PY & PoY).
    split; [exact HY|]. split; [exact SY|]. split; [exact PY|]. split; [exact PoY|].
    pose proof HY as (DY & _).
    rewrite (ZdDeflInvG11U.hn_gz0 Y PY ltac:(rewrite SY; reflexivity)) in DY. exact DY.
  Qed.
End HXE.
