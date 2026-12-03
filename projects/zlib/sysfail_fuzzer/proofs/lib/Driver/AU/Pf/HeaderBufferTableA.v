(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderNewTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderTableNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
Section View.
Context {rc:runConstT}.
  Lemma lrx_tA : forall m (d : DS) ps LA LBL HA t', LibRepFullA.librepFullAH HA m d ps LA LBL -> ZtRepA.trepA m t' LA HA ->
    (forall a, ZtRepA.tfpA t' LA HA a -> ZtRepA.tfpA (d_t d) LA HA a) ->
    ZtInvU.ztinv (sd_t d t') ->
    LibRepFullA.librepFullAH HA m (sd_t d t') ps LA LBL.
  Proof.
    intros m d ps LA LBL HA t' (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) TR' TF ZI'.
    unfold LibRepFullA.librepFullAH,LibRepA.librepAx. cbn [d_t d_h d_blocks sd_t].
    split; [exact ST|]. split; [split; [exact TR'| exact SL]|]. split; [exact LB|]. split; [exact PM|].
    split; [intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (TF a Ht))|].
    split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI'|]]]]].
    intros i a bs Hi HBi Hs Ht. exact (BT i a bs Hi HBi Hs (TF a Ht)).
  Qed.
  Lemma tfp_ibuf_put_freshA : forall t LA HA id g (b : ibufs),
    ~ In id (map fst (zt_ibufs t)) -> hd_lookup (zt_heads t) id = g ->
    ib_extra b = gzh_extra g -> ib_name b = gzh_name g -> ib_comm b = gzh_comment g ->
    forall a, ZtRepA.tfpA (zt_set_ibufs t (ib_update (zt_ibufs t) id b)) LA HA a -> ZtRepA.tfpA t LA HA a.
  Proof.
    intros t LA HA id g b NI HG E1 E2 E3 a [Ha|(r & Hr & Ra)]; [left; exact Ha| right]. exists r. split; [| exact Ra].
    unfold ZtRepA.trep_rangesA in *. cbn [zt_set_ibufs zt_ibufs zt_heads] in Hr.
    apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr| right].
    apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left| right; exact Hr].
    apply in_flat_map in Hr. destruct Hr as ([k v] & He & Hr). apply LibRepP.zi_ib_update_in in He.
    destruct He as [(-> & ->)|He].
    - exfalso. unfold ZtRepA.view_rangesA in Hr. cbn [zt_set_ibufs zt_heads] in Hr. rewrite HG, E1, E2, E3 in Hr.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); cbn in Hr; exact Hr.
    - apply in_flat_map. exists (k, v). split; [exact He|].
      unfold ZtRepA.view_rangesA in *. cbn [zt_set_ibufs zt_heads] in Hr. exact Hr.
  Qed.
Lemma ztinvA_ibuf_put : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & GZ & ER) Hid ND. unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP, ZtInvU.GZ_SLOT_MODE, ZtInvU.ZT_ERRNO_RANGE in *.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (LibRepP.zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply LibRepP.zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| split;[exact WB|split;[exact DH|split;[exact (ZtInvGzU.GZ_SLOT_MODE_h d _ eq_refl GZ)|exact ER]]]]].
    + intros e z ds Hin Hp C. destruct (LibRepP.zi_ib_update_keys_inv _ _ _ _ C) as [E|C'];
        [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right].
      apply LibRepP.zi_ib_update_keys_in. exact Gv.
    + exact IC.
Qed.
Lemma hd_lookup_snocA : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) -> hd_lookup (l ++ [(id, g)]) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g NI; cbn [app hd_lookup map fst In] in *.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. apply IH. tauto.
Qed.
Lemma file_view m (dx:DS) ps LA LBL HA h :
 let id:=zt_next_hid (d_t dx) in
 let tn:=snd(zt_new_head (d_t dx) h) in let d:=sd_t dx tn in
 let ib:={|ib_extra:=gzh_extra h;ib_name:=gzh_name h;ib_comm:=gzh_comment h|} in
 LibRepFullA.librepFullAH HA m d ps LA LBL -> ZtInvU.ztinv dx ->
 zt_heads tn = zt_heads (d_t dx)++[(id,h)] ->
 ~In id (map fst (zt_heads (d_t dx))) -> ~In id (map fst (zt_ibufs (d_t dx))) ->
 LibRepFullA.librepFullAH HA m (sd_t d (zt_set_ibufs tn (ib_update (zt_ibufs tn) id ib))) ps LA LBL.
Proof.
 intros id tn d ib old original hd nh nb.
 pose proof old as (_ & (T & _) & _ & _ & _ & _ & _ & _ & _ & ZI & _).
 pose proof original as ((_ & pos) & _ & def & _ & view & _).
 assert (get:hd_lookup (zt_heads tn) id=h) by (rewrite hd;now apply hd_lookup_snocA).
 assert (hit:In id (map fst (zt_heads tn))) by (rewrite hd,map_app;apply in_or_app;right;now left).
 assert (notview:zt_ihdr tn<>id).
 { change (zt_ihdr (d_t dx)<>id). intros e. apply nb. rewrite <-e. apply view. unfold id in *;lia. }
 apply (lrx_tA _ _ _ _ _ _ _ old).
 - eapply HeaderTableNativeA.trepA_ibuf_put_ok;[exact T|unfold id;lia|exact notview|].
   cbv zeta. rewrite get. unfold ib. cbn [ib_extra ib_name ib_comm];tauto.
 - apply (tfp_ibuf_put_freshA tn LA HA id h ib nb get);reflexivity.
 - apply (ztinvA_ibuf_put d id ib ZI hit). intros e z st member obj.
   destruct (def e z st member obj) as [zero|[belongs _]]. unfold id;lia. intros same;apply nh;now rewrite <-same.
Qed.
End View.
