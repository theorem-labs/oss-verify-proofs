(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require DeflSlow6_1p Defl6p_E8M Defl6x_Tp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflSafeG2U ZdDeflFrG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdSafe0bP.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation CS6pB := (Defl6g_M.strat_safe ZdSafe0bP.STS6pB ZdSafe0bP.FAS6pB ZdSafe0bP.SLS6pB ZdSafe0bP.HUS6pB
                                             ZdSafe0bP.RLS6pB).

 
Lemma DWFp_of_free : forall s, DeflSlow6_1_free.DWF s -> DeflSlow6_1p.DWF s.
Proof. intros s []. constructor; assumption. Qed.

 
Definition BSEP (s : deflate_state) (f : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 Y, 512 <= PBL -> PBL = ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    DIGc ws hs PBL ILEN OCAP tot0 Y ->
    ds_status Y = BUSY_STATE -> ds_pending Y = 0 -> ds_pending_out Y = 0 ->
    dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0) -> Defl6x_G.bsafe_f CS6pB s f Y.

Section S7.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

   
  Theorem SAFEG6pB_of : forall gzh s f, DIGc ws hs PBL ILEN OCAP tot0 s -> 0 <= f <= 5 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
     
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U.Defl6x_T0.hcase s -> forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f CS6pB s f Y) ->
     
    (~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U.Defl6x_T0.hcase s -> Defl6p_E8M.dsafe6ph CS6pB s f) ->
    ZdSafe0bP.SAFEG6pB gzh s f.
  Proof.
    intros gzh s f Hs F AO AI W NI RK HD BS NH.
    unfold ZdSafe0bP.SAFEG6pB, Defl6x_Tp.SAFEGxp.
    split; [exact (DWFp_of_free s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflSafeG2U.DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs))|].
    split; [| exact NH].
    intros Hc. pose proof Hc as (HS & _).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflFrG3U.hcase_DIGc3 ws hs PBL ILEN OCAP tot0 HPBL CS6pB gzh s f Hs F Hc AO AI W2 NI RK HD (BS Hc)).
  Qed.

   
  Theorem SAFEG6pB_of_bse : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc ws hs PBL ILEN OCAP tot0 s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> (ds_status s = GZIP_STATE -> Defl6_M_free.G3 s f) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    BSEP s f -> (~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U.Defl6x_T0.hcase s -> Defl6p_E8M.dsafe6ph CS6pB s f) ->
    ZdSafe0bP.SAFEG6pB gzh s f.
  Proof.
    intros gzh s f BY Hs F IL OC AO AI W NG NI RK HD BS NH.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
    apply (SAFEG6pB_of gzh s f Hs F AO AI W NI RK HD); [| exact NH].
    intros Hc Y E. pose proof Hc as (HS & HG).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
    assert (G : ds_gzhead s <> 0).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflSafeG2U.hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
      destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
      destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
      destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
      destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
      destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
      cbn in H4. discriminate H4. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflFrG3U.HX_cases3 ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs ltac:(lia) Hc W2 G NG Y E)
      as (HY & SY & PY & PoY & DY).
    exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL OC HY SY PY PoY DY).
  Qed.
End S7.
