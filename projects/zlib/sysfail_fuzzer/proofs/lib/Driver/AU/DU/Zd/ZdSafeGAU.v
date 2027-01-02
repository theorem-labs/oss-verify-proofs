(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBlock Require Strategy.
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4 DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DflA6a_F. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU ZdGzkFbsU ZdGzkFb2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG8U
  ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdGzkHuffU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdGzkRleU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdGzkFastU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdGzkSlowU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflBseU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflFrG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflNhU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdSafeA0U.
Import ListNotations.
Local Open Scope Z_scope.
Lemma FBSAFE6u_gz : forall s g buf len last,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) buf len last <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u s buf len last.
Proof. intros. cbv beta delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.fb_extra6u]. gzkf g. Qed.
Section Gz.
  Variable g : Z.
  Hypothesis STAgz : forall Y f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead Y g) f <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA Y f.
  Theorem CSAFEA_gz : forall Y f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead Y g) f <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA Y f.
  Proof using STAgz.
    intros Y f. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA, DflA6a_F.strat_safeA, DeflateBlock.Strategy.ready. rewrite gzsw_ds_level, gzsw_ds_strategy.
    pose proof (fun s b l t => FBSAFE6u_gz s g b l t) as FBgz.
    destruct (ds_level Y =? 0); [exact (STAgz Y f)|].
    destruct (ds_strategy Y =? 2); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkHuffU.huff_safe6u_gz g OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_strategy Y =? 3); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkRleU.rle_safe6u_gz g OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_level Y <=? 3);
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkFastU.fast_safe6u_gz g OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u FBgz Y f)
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkSlowU.slow_safe6u_gz g OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u FBgz Y f)].
  Qed.
End Gz.
Definition BSEA (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (f : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 Y, 512 <= PBL -> PBL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 Y ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status Y = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_out Y = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead Y 0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6x_G.bsafe_f OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f Y.
Section ST.
  Hypothesis STA : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level X = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA X f.
  Hypothesis STAgz0 : forall Y f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead Y 0) f <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA Y f.
  Theorem BSEA_of : forall s f, 0 <= f <= 5 -> BSEA s f.
  Proof using STA STAgz0.
    intros s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
    - intros Y'. exact (CSAFEA_gz 0 STAgz0 Y' f).
    - exact (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HP f Hf (STA ws hs PBL ILEN OCAP tot0 f Hf HI)).
  Qed.
  Section FR.
    Variables (ws hs PBL ILEN OCAP tot0 : Z).
    Hypothesis HPBL : 512 <= PBL.
    Hypothesis HOCAP : OCAP < 2 ^ 31.
    Local Notation DIGc := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0).
    Theorem SAFEGA_of3 : forall gzh s f, DIGc s -> 0 <= f <= 5 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap s = 2) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6h_M.rank_err s f = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gzh s ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hcase s -> forall Y, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6x_G.HX gzh s f = (Y, None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6x_G.bsafe_f OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f Y) ->
      (~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh s f.
    Proof using HPBL.
      intros gzh s f Hs F AO AI W NI RK HD BS NH.
      unfold DeflOblA.SAFEGA.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSafeG2U.DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs)|].
      split; [| exact NH].
      intros Hc. pose proof Hc as (HS & _).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflFrG3U.hcase_DIGc3 ws hs PBL ILEN OCAP tot0 HPBL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh s f Hs F Hc AO AI W2 NI RK HD
               (BS Hc)).
    Qed.
    Theorem SAFEGA_of_bse3 : forall gzh s f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeflInvG3U.bytes (match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gzh_extra gzh with Some l => l | None => [] end) ->
      DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap s = 2) -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.GZIP_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.Defl6_M_free.G3 s f) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6h_M.rank_err s f = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gzh s ->
      BSEA s f -> (~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh s f.
    Proof using HOCAP HPBL.
      intros gzh s f BY Hs F IL AO AI W NG NI RK HD BS NH.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
      apply (SAFEGA_of3 gzh s f Hs F AO AI W NI RK HD); [| exact NH].
      intros Hc Y E. pose proof Hc as (HS & HG).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
      assert (G : ds_gzhead s <> 0).
      { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSafeG2U.hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
        destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
        destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
        destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
        destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
        destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
        cbn in H4. discriminate H4. }
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflFrG3U.HX_cases3 ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs ltac:(lia) Hc W2 G NG Y E)
        as (HY & SY & PY & PoY & DY).
      exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL HOCAP HY SY PY PoY DY).
    Qed.
    Theorem NHA : forall s f, DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) = 0 ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap s = 2) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> f = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_FINISH /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm s) = 0) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6h_M.rank_err s f = false ->
      BSEA s f -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f.
    Proof using HOCAP HPBL STA.
      intros s f Hs F IL AO AI NI W F666 RK BS NHC.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflNhU.NH_core ws hs PBL ILEN OCAP tot0 HPBL HOCAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA s f Hs F AO AI NI W F666 RK
               (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HPBL f F (STA ws hs PBL ILEN OCAP tot0 f F IL)));
        [| exact NHC].
      intros EB G.
      assert (H4 : hdr4 (ds_status s) = false) by (rewrite EB; reflexivity).
      pose proof Hs as (D & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflNhU.hn_get s H4) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Glb).
      pose proof (co_pbl _ _ _ _ _ _ _ D) as EPB. rewrite Glb in EPB.
      pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
      assert (Hx : DIGc (X3 s f) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0).
      { unfold G3 in G. unfold X3, X2, X1 in G |- *.
        destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota in G |- *.
        - assert (P1 : ds_pending (set_last_flush s f) = 0) by (destruct s; exact P0).
          split; [exact H1|]. split; [exact P1|]. exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P1).
        - specialize (G P0).
          destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
            as (Hx & Hao & _ & _).
          destruct (Hao G) as (Px & Pox). split; [exact Hx|]. split; [exact Px | exact Pox]. }
      destruct Hx as (Hx & Px & Pox).
      pose proof (X3_keeps s f) as (Ks & _).
      assert (D3 : dcore ws hs PBL ILEN OCAP tot0 (set_gzhead (X3 s f) 0)).
      { pose proof Hx as (D3 & _). rewrite (hn_gz0 (X3 s f) Px ltac:(rewrite Ks, EB; reflexivity)) in D3. exact D3. }
      exact (BS ws hs PBL ILEN OCAP tot0 (X3 s f) HPBL (eq_sym EPB) IL HOCAP Hx ltac:(rewrite Ks; exact EB) Px Pox D3).
    Qed.
  End FR.
End ST.
