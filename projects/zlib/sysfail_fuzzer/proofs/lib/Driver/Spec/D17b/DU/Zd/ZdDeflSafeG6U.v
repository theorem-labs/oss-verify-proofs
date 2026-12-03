(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeG4U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflSafeG5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
Import ListNotations.

Local Open Scope Z_scope.

Section HXC.

  Variables (ws hs PBL ILEN OCAP tot0 : Z).

  Hypothesis HPBL : 512 <= PBL.

  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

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

End HXC.
