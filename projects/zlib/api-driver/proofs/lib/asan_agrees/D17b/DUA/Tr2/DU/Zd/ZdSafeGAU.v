(*              (W4b part a,           ): DeflOblA.SAFEGA CSAFEA at a live call's run state with a header record
   (gzhead <> 0),         / unit-d's FG road at CSAFEA in place of U's CS6x. Every lemma on that road is generic in the
   block SAFE except the last steps, which are restated here:
   - FBSAFE6u_gz (       's gzk tactic) and CSAFEA_gz: CSAFEA reads no gzhead (       's arm transfers ZdGzk*U at
     FBSAFE6u; stored's transfer a Section hypothesis STAgz, with stored's SAFE STA, as in ZdSafeA0U);
   - BSEA (ZdDeflSafeG7U.BSE at CSAFEA) from ZdDeflBseU.BSE_gen;
   - SAFEGA_of_bse3 (ZdDeflFrG3U.SAFEG6x_of_bse3's proof over FrG3U's generic hcase_DIGc3 / HX_cases3);
   - NHA (unit-d's ZdDeflNh2U.NH_of over ZdDeflNhU.NH_core at CSAFEA).
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6 DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4 DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflOblA DeflInstA DflA6a_F DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU ZdGzkFbsU ZdGzkFb2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG8U ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdGzkHuffU ZdGzkRleU ZdGzkFastU ZdGzkSlowU ZdDeflBseU ZdDeflSafeG2U ZdDeflFrG3U ZdDeflNhU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DU.Zd Require ZdSafeA0U.
Import ListNotations.
Local Open Scope Z_scope.

(** FBSAFE6u (CSAFEA's flush-block SAFE) reads no gzhead *)
Lemma FBSAFE6u_gz : forall s g buf len last,
  TFB6u_1.FBSAFE6u (set_gzhead s g) buf len last <-> TFB6u_1.FBSAFE6u s buf len last.
Proof. intros. cbv beta delta [TFB6u_1.FBSAFE6u TFB6u_1.fb_extra6u]. gzkf g. Qed.

Section Gz.
  Variable g : Z.
  (** stored's transfer (ZdSafeStoredAU) *)
  Hypothesis STAgz : forall Y f, DStA6a_Y.DSTORED_SAFEA (set_gzhead Y g) f <-> DStA6a_Y.DSTORED_SAFEA Y f.

  Theorem CSAFEA_gz : forall Y f, DeflInstA.CSAFEA (set_gzhead Y g) f <-> DeflInstA.CSAFEA Y f.
  Proof.
    intros Y f. unfold DeflInstA.CSAFEA, DflA6a_F.strat_safeA. rewrite gzsw_ds_level, gzsw_ds_strategy.
    pose proof (fun s b l t => FBSAFE6u_gz s g b l t) as FBgz.
    destruct (ds_level Y =? 0); [exact (STAgz Y f)|].
    destruct (ds_strategy Y =? 2); [exact (ZdGzkHuffU.huff_safe6u_gz g TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_strategy Y =? 3); [exact (ZdGzkRleU.rle_safe6u_gz g TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_level Y <=? 3);
      [exact (ZdGzkFastU.fast_safe6u_gz g TFB6u_1.FBSAFE6u FBgz Y f)
      | exact (ZdGzkSlowU.slow_safe6u_gz g TFB6u_1.FBSAFE6u FBgz Y f)].
  Qed.
End Gz.

(**        's BSE at CSAFEA: the block part's precondition at every block entry FG's invariant reaches *)
Definition BSEA (s : deflate_state) (f : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 Y, 512 <= PBL -> PBL = ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    DIGc ws hs PBL ILEN OCAP tot0 Y ->
    ds_status Y = BUSY_STATE -> ds_pending Y = 0 -> ds_pending_out Y = 0 ->
    dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0) -> Defl6x_G.bsafe_f DeflInstA.CSAFEA s f Y.

Section ST.
  (** stored's SAFE at a level-0 drained BUSY state and its gzhead transfer (ZdSafeStoredAU) *)
  Hypothesis STA : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
    ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> ds_level X = 0 -> DStA6a_Y.DSTORED_SAFEA X f.
  Hypothesis STAgz0 : forall Y f, DStA6a_Y.DSTORED_SAFEA (set_gzhead Y 0) f <-> DStA6a_Y.DSTORED_SAFEA Y f.

  (** ZdDeflBse2U.BSE_U at CSAFEA *)
  Theorem BSEA_of : forall s f, 0 <= f <= 5 -> BSEA s f.
  Proof.
    intros s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
    apply (ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
    - intros Y'. exact (CSAFEA_gz 0 STAgz0 Y' f).
    - exact (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HP f Hf (STA ws hs PBL ILEN OCAP tot0 f Hf HI)).
  Qed.

  Section FR.
    Variables (ws hs PBL ILEN OCAP tot0 : Z).
    Hypothesis HPBL : 512 <= PBL.
    Hypothesis HOCAP : OCAP < 2 ^ 31.
    Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

    (** ZdDeflFrG3U.SAFEG6x_of3 at SAFEGA CSAFEA *)
    Theorem SAFEGA_of3 : forall gzh s f, DIGc s -> 0 <= f <= 5 ->
      0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
      (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
      cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
      (Defl6x_T0.hcase s -> forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f DeflInstA.CSAFEA s f Y) ->
      (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh DeflInstA.CSAFEA s f) ->
      DeflOblA.SAFEGA DeflInstA.CSAFEA gzh s f.
    Proof.
      intros gzh s f Hs F AO AI W NI RK HD BS NH.
      unfold DeflOblA.SAFEGA.
      split; [exact (ZdDeflSafeG2U.DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs)|].
      split; [| exact NH].
      intros Hc. pose proof Hc as (HS & _).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
      exact (ZdDeflFrG3U.hcase_DIGc3 ws hs PBL ILEN OCAP tot0 HPBL DeflInstA.CSAFEA gzh s f Hs F Hc AO AI W2 NI RK HD
               (BS Hc)).
    Qed.

    (** ZdDeflFrG3U.SAFEG6x_of_bse3 at SAFEGA CSAFEA *)
    Theorem SAFEGA_of_bse3 : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
      DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
      (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> (ds_status s = GZIP_STATE -> Defl6_M_free.G3 s f) ->
      cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
      BSEA s f -> (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh DeflInstA.CSAFEA s f) ->
      DeflOblA.SAFEGA DeflInstA.CSAFEA gzh s f.
    Proof.
      intros gzh s f BY Hs F IL AO AI W NG NI RK HD BS NH.
      destruct (ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
      apply (SAFEGA_of3 gzh s f Hs F AO AI W NI RK HD); [| exact NH].
      intros Hc Y E. pose proof Hc as (HS & HG).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
      assert (G : ds_gzhead s <> 0).
      { destruct (ZdDeflSafeG2U.hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
        destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
        destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
        destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
        destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
        destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
        cbn in H4. discriminate H4. }
      destruct (ZdDeflFrG3U.HX_cases3 ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs ltac:(lia) Hc W2 G NG Y E)
        as (HY & SY & PY & PoY & DY).
      exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL HOCAP HY SY PY PoY DY).
    Qed.

    (** ZdDeflNh2U.NH_of at CSAFEA *)
    Theorem NHA : forall s f, DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> cs_next_in (ds_strm s) = 0 ->
      (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
      (ds_status s = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm s) = 0) ->
      Defl6h_M.rank_err s f = false ->
      BSEA s f -> ~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh DeflInstA.CSAFEA s f.
    Proof.
      intros s f Hs F IL AO AI NI W F666 RK BS NHC.
      apply (ZdDeflNhU.NH_core ws hs PBL ILEN OCAP tot0 HPBL HOCAP DeflInstA.CSAFEA s f Hs F AO AI NI W F666 RK
               (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HPBL f F (STA ws hs PBL ILEN OCAP tot0 f F IL)));
        [| exact NHC].
      intros EB G.
      assert (H4 : hdr4 (ds_status s) = false) by (rewrite EB; reflexivity).
      pose proof Hs as (D & _).
      pose proof (ZdDeflNhU.hn_get s H4) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Glb).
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
