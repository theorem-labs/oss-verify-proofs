(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                    the BOTH edition of                   (the      tree's bytes): the path twin, and by hand
   the HOME of one name: `CSAFEA` is Both.D6A.DeflSafeDefsA's (            's        of         re-homed out of
   DeflInstA; written by its whole path). Every laid both statement it cites is the template's words.
   The template's header follows. *)
(*              (W4b part c on SAFEW,           ;           "SAFEW isthe route"): DeflTopWA.SAFEW at a call's run state,
   gzhead 0, for every call with output room.
   - [livew_dcore]: LIVEW (the facts deflate()'s front reads) from DeflInvCore's run-state invariant dcore, with no
     live-call premise: ZdSafe0aU.dliveh_Y's status / range facts and pend_front's entry flush, re-proved without the
     FINISH / input premise (ZdSafe0aU's Section takes every premise by Default Proof Using All);
   - [front_live]: when the front goes on (DeflChainA_M.front_g returns None), the call is live: FINISH only at Z_FINISH
     with no input, no RANK error, and the entry flush leaves room (G3);
   - [safeW0_of]: DWF and SAFEW CSAFEA at the run state of a DI state, from the two and ZdDfactsA0U.safeA0_of under
     the front's continuation (stored's SAFE: ZdSafeStoredAU.sta).
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees TreeModel SendModel
  DeflateLz DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 DeflateInv DeflInvCore DeflateInvKeep RefDeflateRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdSafe0aU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdDfactsA0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdSafeStoredAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG2U.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** * LIVEW from the run-state invariant (no live-call premise) *)
Lemma livew_dcore : forall ws hs PBL ILEN OCAP tot0 f Y, 512 <= PBL -> OCAP < 2 ^ 31 -> 0 <= f <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 Y -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.LIVEW Y f.
Proof.
  intros ws hs PBL ILEN OCAP tot0 f Y HPBL HOCAP Hf DY AO AI NI.
  pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  pose proof (proj1 (deflateStateCheck_ok Y) (cf_check _ CY)) as ST. unfold dstatus_ok in ST.
  assert (P17 : PBL <= 2 ^ 17) by lia.
  assert (D1 : dcore ws hs PBL ILEN OCAP tot0 (X1 Y f)) by exact (dcore_set_last_flush _ _ _ _ _ _ Y f DY ltac:(lia)).
  unfold DeflTopWA.LIVEW.
  split; [unfold DflA6a_2.dstat_anyA; lia|].
  split; [exact AO|]. split; [lia|]. split; [lia|]. split; [exact NI|]. split; [lia|].
  split; [rewrite (dc_ilen _ _ _ _ CLY); lia|].
  intros P.
  pose proof (ZdSafe0aU.slf_keeps Y f) as (K1s & K1p & K1po & K1st & K1w & K1sn & K1lk & K1lv & K1sg).
  change (set_last_flush Y f) with (X1 Y f) in K1s, K1p, K1po, K1st, K1w, K1sn, K1lk, K1lv, K1sg |- *.
  assert (SN1 : ds_sym_next (X1 Y f) = 0) by (rewrite K1sn; exact (di_pendsym _ _ _ _ IY P)).
  destruct (dcore_fp_any _ _ _ _ _ _ HPBL (X1 Y f) D1 SN1)
    as (D2 & FL2 & PO2 & St2 & Lk2 & Sn2 & W2 & Lv2 & Sg2 & Ma2 & Ai2 & Ao2 & Bv2).
  rewrite PbY.
  split; [exact (ZdSafe0aU.fp_pre6_of_ok PBL OCAP (X1 Y f) HOCAP P17 (dcore_fp_ok _ _ _ _ _ _ HPBL (X1 Y f) D1))|].
  pose proof D2 as [_ _ CL2 _ _ _]. pose proof (dc_ao _ _ _ _ CL2) as Ao0.
  rewrite K1st in Ao2. rewrite St2, K1s. rewrite Ai2, K1st.
  split; [lia|]. split; [lia | reflexivity].
Qed.

(** * When deflate()'s front goes on, the call is live *)
Lemma front_live : forall Y f X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.LIVEW Y f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.front_g f Y = (X, None) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> f = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FINISH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) = 0)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6h_M.rank_err Y f = false /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.Defl6_M_free.G3 Y f.
Proof.
  intros Y f X LW EF.
  pose proof LW as (_ & _ & _ & _ & _ & _ & _ & HFP).
  pose proof (ZdSafe0aU.slf_keeps Y f) as (K1s & K1p & K1po & K1st & _).
  revert EF. unfold DeflChainA_M.front_g. cbv zeta.
  destruct (deflateStateCheck Y || Z.ltb Z_BLOCK f || Z.ltb f 0); [intros EF; discriminate EF|].
  destruct (Z.eqb (ds_status Y) FINISH_STATE && negb (Z.eqb f Z_FINISH)) eqn:E1;
    [destruct (err_return Y Z_STREAM_ERROR); intros EF; discriminate EF|].
  destruct (Z.eqb (cs_avail_out (ds_strm Y)) 0);
    [destruct (err_return Y Z_BUF_ERROR); intros EF; discriminate EF|].
  rewrite K1p.
  assert (F4 : ds_status Y = FINISH_STATE -> f = Z_FINISH).
  { intros E. rewrite (proj2 (Z.eqb_eq _ _) E) in E1. cbn [andb] in E1.
    apply Bool.negb_false_iff, Z.eqb_eq in E1. exact E1. }
  destruct (Z.eqb_spec (ds_pending Y) 0) as [P0|P0]; cbn [negb].
  - (* nothing pending: the RANK test, then the FINISH-with-input test *)
    rewrite K1st.
    destruct ((cs_avail_in (ds_strm Y) =? 0) && (RANK f <=? RANK (ds_last_flush Y)) && negb (f =? Z_FINISH))
      eqn:RT; [destruct (err_return (set_last_flush Y f) Z_BUF_ERROR); intros EF; discriminate EF|].
    cbv beta iota. rewrite K1s, K1st.
    destruct (Z.eqb (ds_status Y) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm Y)) 0)) eqn:FN;
      [destruct (err_return (set_last_flush Y f) Z_BUF_ERROR); intros EF; discriminate EF|].
    intros _.
    split; [| split].
    + intros E. split; [exact (F4 E)|]. rewrite (proj2 (Z.eqb_eq _ _) E) in FN. cbn [andb] in FN.
      apply Bool.negb_false_iff, Z.eqb_eq in FN. exact FN.
    + unfold Defl6h_M.rank_err. rewrite P0. cbn [Z.eqb andb]. exact RT.
    + intros P. exfalso. exact (P P0).
  - (* pending bytes: the entry flush, then the FINISH-with-input test *)
    destruct (HFP P0) as (_ & _ & _ & Ai2).
    pose proof (proj2 (Z.eqb_neq _ _) P0) as P0b.
    destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush Y f)))) 0) eqn:A2;
      [cbv beta iota; intros EF; discriminate EF|].
    cbv beta iota.
    rewrite (proj1 (ZdDeflInvG2U.fp_keep (set_last_flush Y f))), K1s, Ai2.
    destruct (Z.eqb (ds_status Y) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm Y)) 0)) eqn:FN;
      [destruct (err_return (flush_pending (set_last_flush Y f)) Z_BUF_ERROR); intros EF; discriminate EF|].
    intros _.
    split; [| split].
    + intros E. split; [exact (F4 E)|]. rewrite (proj2 (Z.eqb_eq _ _) E) in FN. cbn [andb] in FN.
      apply Bool.negb_false_iff, Z.eqb_eq in FN. exact FN.
    + unfold Defl6h_M.rank_err. rewrite P0b. reflexivity.
    + intros _. unfold X3. rewrite P0b. cbv beta iota. unfold X2, X1. apply Z.eqb_neq. exact A2.
Qed.

(** * DWF and SAFEW at the run state of a DI state, any call with output room (ZdDfactsA0U.safeA0_of's form) *)
Theorem safeW0_of : forall (s0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (zc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZCall) (f : Z) (gzh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateInv.DI s0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateRel.zcall_ok zc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.DADLER2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zc_strm zc)) -> 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize s0 * 4 ->
  0 <= f <= 5 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zc_avail_out zc < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zc_input zc) < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm_of_call zc))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm_of_call zc)) f.
Proof.
  intros s0 zc f gzh DI0 ZC AD HP Hf AOc ILc.
  pose proof (dcore_entry (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc))
                (zc_avail_out zc) (zs_total_out (zc_strm zc)) s0 zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  pose proof D as [CY _ _ _ _ _].
  assert (LW : DeflTopWA.LIVEW (set_strm s0 (cstrm_of_call zc)) f).
  { apply (livew_dcore _ _ _ _ _ _ f _ HP (proj2 AOc) Hf D); unfold cstrm_of_call;
      cbn [ds_strm set_strm cs_avail_out cs_avail_in cs_next_in]; [lia | exact ILc | reflexivity]. }
  split.
  { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafe0bU.DWF_of_dcfg; [exact CY|]. unfold cstrm_of_call.
    cbn [ds_strm set_strm cs_avail_out]. lia. }
  split; [exact LW|].
  intros X EF. destruct (front_live _ f X LW EF) as (F666 & RK & _).
  apply (ZdDfactsA0U.safeA0_of ZdSafeStoredAU.sta s0 zc f gzh DI0 ZC AD HP Hf AOc ILc); [| exact RK].
  intros E. assert (E' : ds_status (set_strm s0 (cstrm_of_call zc)) = FINISH_STATE) by (destruct s0; exact E).
  destruct (F666 E') as (F4 & A0). split; [exact F4|].
  unfold cstrm_of_call in A0. cbn [ds_strm set_strm cs_avail_in] in A0.
  revert A0. destruct (zc_input zc) as [|b r]; intros A0; [reflexivity|].
  exfalso. unfold zlength in A0. cbn [length] in A0. lia.
Qed.
