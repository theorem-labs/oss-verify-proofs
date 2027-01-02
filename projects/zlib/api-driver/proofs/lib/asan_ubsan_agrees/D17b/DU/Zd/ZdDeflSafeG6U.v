(*         (Part D, FG (C),           ): SAFEG6x's header case, part 6: every Y with Defl6x_G.HX = (Y, None) at a
   header-case run state with DIGc is a block entry FG's invariant covers (HX_cases): nothing left pending after the
   front's flush gives ZdDeflSafeG4U.HX_entry; bytes left (no room) make the header pass return (ZdDeflSafeG5U.hdr_some).
   So bsafe_f is needed only at BUSY states with nothing pending whose record-free copy has DeflInvCore's dcore. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG4U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflSafeG5U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.

Section HXC.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (** bytes left after the front's flush at a header state: no room, NR *)
  Lemma X3_NR : forall s f, DIGc s -> hdr4 (ds_status s) = true -> ds_pending (Defl6_M_free.X3 s f) <> 0 ->
    NR (Defl6_M_free.X3 s f) /\ ds_status (Defl6_M_free.X3 s f) = ds_status s.
  Proof.
    intros s f Hs H4 P. pose proof Hs as (D & B & BB & HH & GZ). destruct (HH H4) as (B8 & _ & _).
    destruct (run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs)
      as (EP & qPp & qPo & qPop & _ & _ & _ & _ & _ & _ & _ & _ & qAo & _ & _ & _ & qBl & qLb & _).
    revert P. unfold Defl6_M_free.X3, Defl6_M_free.X2, Defl6_M_free.X1.
    destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota; intros P.
    - exfalso. apply P. destruct s; exact P0.
    - assert (E1 : ds_pending (set_last_flush s f) = ds_pending s /\ ds_bi_valid (set_last_flush s f) = ds_bi_valid s
                   /\ ds_strm (set_last_flush s f) = ds_strm s /\ ds_status (set_last_flush s f) = ds_status s
                   /\ ds_pending_buf_size (set_last_flush s f) = ds_pending_buf_size s)
        by (destruct s; repeat split).
      destruct E1 as (Ep & Eb & Em & Es & Ez).
      pose proof (ZdDeqEarlyU.flush_pending_counts (set_last_flush s f) ltac:(rewrite Eb; lia) ltac:(rewrite Ep; lia)
                    ltac:(rewrite Em; lia) ltac:(rewrite Ep; lia)) as (F1 & F2 & _ & F4 & _ & F6).
      assert (BB0 : ZArmsD.dslp_bit_bytes (ds_bi_valid (set_last_flush s f)) = 0).
      { rewrite Eb. unfold ZArmsD.dslp_bit_bytes. destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|].
        destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia | reflexivity]. }
      rewrite BB0, Ep, Em in F1. rewrite BB0, Ep, Em in F2.
      assert (PBS : ds_pending_buf_size s = PBL).
      { pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D) as (_ & _ & X & _).
        pose proof (hn_fields s) as (_ & _ & _ & _ & _ & Fz). rewrite Fz in X. exact X. }
      split; [| rewrite F4; exact Es].
      unfold NR. rewrite fp_pbs, Ez. split; [lia|]. split; [lia|]. split; [lia | exact F6].
  Qed.

  (** the header pass going on to the blocks starts from a block entry FG covers *)
  Lemma HX_cases : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> -2 <= f <= 5 -> Defl6x_T0.hcase s -> ds_wrap s = 2 -> ds_gzhead s <> 0 ->
    (ds_status s = GZIP_STATE -> ds_pending s = 0) ->
    forall Y, Defl6x_G.HX gzh s f = (Y, None) ->
    DIGc Y /\ ds_status Y = BUSY_STATE /\ ds_pending Y = 0 /\ ds_pending_out Y = 0
    /\ dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0).
  Proof.
    intros gzh s f BY Hs F Hc W G NP Y E.
    destruct (Z.eq_dec (ds_pending (Defl6_M_free.X3 s f)) 0) as [P|P].
    - exact (HX_entry ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs F Hc W G P Y E).
    - exfalso. pose proof Hc as (HS & _).
      destruct (hstat_cases _ HS) as [Gz|H4].
      + apply P. unfold Defl6_M_free.X3. rewrite (proj2 (Z.eqb_eq _ _) (NP Gz)). destruct s; exact (NP Gz).
      + destruct (X3_NR s f Hs H4 P) as (N & Sx).
        assert (S5 : ds_status (Defl6_M_free.X3 s f) = EXTRA_STATE \/ hstat3 (ds_status (Defl6_M_free.X3 s f))).
        { rewrite Sx. unfold hdr4 in H4. unfold hstat3.
          destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
          destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
          destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
          destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
          cbn in H4. discriminate H4. }
        apply (hdr_some gzh _ N S5). unfold Defl6x_G.HX in E. rewrite E. reflexivity.
  Qed.
End HXC.
