(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore Deflate RefDeflateEnd1 SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdSafe0aU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdNormT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflF0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFacts0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflSplitGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflNhU.
Import ListNotations.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Open Scope Z_scope.

Unset Lia Cache.

Section F.

  Variables (ws hs PBL ILEN OCAP tot0 : Z).

  Hypothesis HPBL : 512 <= PBL.

  Hypothesis HOCAP : OCAP < 2 ^ 31.

  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  Lemma front_X : forall s f, DIGc s -> -2 <= f <= 5 -> hdr4 (ds_status s) = false -> 0 <= ds_status s < 2 ^ 31 ->
    ds_pending s <> 0 ->
    fp_pre6 PBL (X1 s f) /\ 0 <= cs_avail_out (ds_strm (X2 s f)) < 2 ^ 31 /\ 0 <= ds_status (X2 s f) < 2 ^ 31
    /\ ds_status (X2 s f) = ds_status s /\ cs_avail_in (ds_strm (X2 s f)) = cs_avail_in (ds_strm s).
  Proof.
    intros s f Hs F H4 SR P.
    pose proof Hs as (D0 & _). pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D0) as BB0.
    pose proof (X1_keeps s f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
    fold (X1 s f) in H1.
    assert (P1 : ds_pending (X1 s f) <> 0) by (rewrite K1p; exact P).
    assert (H41 : hdr4 (ds_status (X1 s f)) = false) by (rewrite K1s; exact H4).
    destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (X1 s f) H1 P1) as (H2 & _ & _ & S2 & A2 & O2).
    fold (X2 s f) in H2, S2, A2, O2.
    assert (FP : fp_pre6 PBL (X1 s f)).
    { pose proof H1 as (D1 & B1 & BB1 & _). rewrite (ZdDeflNhU.hn_nh _ H41) in D1.
      assert (FPh : forall Y, dc Y -> fp_pre6 PBL Y)
        by (intros Y DYc; exact (ZdSafe0aU.fp_pre6_of_ok PBL OCAP Y HOCAP ltac:(lia) (dcore_fp_ok _ _ _ _ _ _ HPBL Y DYc))).
      destruct (hz (X1 s f)) eqn:Z1.
      - pose proof (hz_bits ws hs PBL ILEN OCAP tot0 _ H1 Z1) as B8.
        apply (ZdDeflNhU.fp_pre6_unzb PBL (X1 s f) ltac:(lia) BB1).
        apply (ZdDeflNhU.fp_pre6_gz PBL (zb (X1 s f)) 0). rewrite <- ZdDeflNhU.zb_gz. exact (FPh _ D1).
      - exact (ZdDeflNhU.fp_pre6_gz PBL (X1 s f) 0 (FPh _ D1)). }
    pose proof H2 as (D2 & _).
    assert (H42 : hdr4 (ds_status (X2 s f)) = false) by (rewrite S2; exact H41).
    pose proof (ZdDeflNhU.hn_get (X2 s f) H42) as (_ & _ & _ & G2m & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as B2. rewrite G2m in B2.
    rewrite K1st in A2, O2. rewrite K1s in S2.
    split; [exact FP|]. split; [lia|]. split; [rewrite S2; exact SR|]. split; [exact S2 | exact A2].
  Qed.

End F.

Definition rcls (ds : deflate_state) (inb : list Z) (out_cap : Z) (z : zstrm) (flush : Z) : Prop :=
  (ds_status ds <> FINISH_STATE /\ flush <> Z_FINISH
     /\ Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = true)
  \/ (ds_status ds = FINISH_STATE /\ flush = Z_FINISH /\ inb <> []).

Lemma rank_err_fin : forall s, Defl6h_M.rank_err s Z_FINISH = false.
Proof. intros s. unfold Defl6h_M.rank_err. replace (negb (Z_FINISH =? 4)) with false by reflexivity. apply andb_false_r. Qed.
