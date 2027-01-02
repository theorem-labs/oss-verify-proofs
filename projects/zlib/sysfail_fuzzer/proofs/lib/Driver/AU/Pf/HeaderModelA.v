(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderPreparedA HeaderRegisterA HeaderGrantViewA HeaderBufferTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateApi2 InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
Lemma same_update l id h : hd_update (hd_update l id h) id h=hd_update l id h.
Proof. induction l as [|[key v] l ih];cbn;[now rewrite Z.eqb_refl|]. destruct (key=?id) eqn:k;cbn;rewrite k;congruence. Qed.
Lemma put (d:DS) h : forall s:PStateA,
 ZArmsGen.hd_put (zt_next_hid(d_t d)) h (HeaderPreparedA.d2 d h) s=mret (tt,HeaderPreparedA.d2 d h) s.
Proof.
 intros s. set (id:=zt_next_hid(d_t d)). set (dx:=HeaderPreparedA.d2 d h).
 change (mret (tt,sd_t dx (zt_set_heads (d_t dx) (hd_update (zt_heads (d_t dx)) id h))) s=mret (tt,dx) s).
 assert (row:zt_heads(d_t dx)=hd_update (zt_heads(d_t d)) id h) by reflexivity.
 rewrite row,same_update,<-row. assert (keep:forall t,zt_set_heads t (zt_heads t)=t) by (intros t;destruct t;reflexivity). rewrite keep. destruct dx;reflexivity.
Qed.
Lemma facts : forall st hid h st' rc h', InflateApi2.inflateGetHeader_m st hid h = (st', rc, h') ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st /\ (h' = h \/ h' = gzh_set_done h 0) /\ (rc = Z_OK \/ rc = Z_STREAM_ERROR)
  /\ (rc = Z_OK -> is_head st' = hid) /\ (rc <> Z_OK -> st' = st).
Proof.
  intros st hid h st' rc h' E. unfold InflateApi2.inflateGetHeader_m in E.
  destruct (Inflate.inflateStateCheck st); [injection E as <- <- <-; unfold Z_OK, Z_STREAM_ERROR; repeat split; auto; intros X; discriminate X|].
  destruct (Z.land (is_wrap st) 2 =? 0); [injection E as <- <- <-; unfold Z_OK, Z_STREAM_ERROR; repeat split; auto; intros X; discriminate X|].
  injection E as <- <- <-. split; [reflexivity|]. split; [right; reflexivity|]. split; [left; reflexivity|].
  split; [reflexivity| intros X; exfalso; apply X; reflexivity].
Qed.

Lemma effects e n co em nm cm st hid st' r h' :
 let h:=HeaderRegisterA.header e n co em nm cm in
 InflateApi2.inflateGetHeader_m st hid h=(st',r,h') -> h'=h /\ (r=Z_OK -> is_head st'=hid) /\ (r<>Z_OK -> st'=st).
Proof.
 intros h E. destruct (facts _ _ _ _ _ _ E) as (_ & H & _ & head & same). split;[destruct H as [-> | ->];reflexivity|tauto].
Qed.
Lemma slot_ok (d:DS) z st st' h r hid hn :
 let tab:=d_t d in
 ZtInvU.ztinv d -> (exists i, (i<length (d_h d))%nat /\ nth i (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z st);h_n:=hn|}) ->
 In hid (map fst (zt_ibufs tab)) -> hd_lookup (zt_heads tab) hid=h -> ZiHdKept.hfit h ->
 InflateApi2.inflateGetHeader_m st hid h=(st',r,h) -> (r=Z_OK -> is_head st'=hid) -> (r<>Z_OK -> st'=st) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA tab {|h_kind:=K_INF;h_p:=Some (ZO_inf z st');h_n:=hn|}.
Proof.
 intros tab zi (i & bound & member) included lookup fits result ok err.
 pose proof (LibLawsSlotSetA.ztinv_slotA d i zi bound) as prior. rewrite member in prior;destruct prior as [old cars].
 split.
 - destruct (Z.eq_dec r Z_OK) as [eq|ne];[right;rewrite (ok eq);now rewrite lookup|now rewrite (err ne)].
 - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_step _ _ (InflateCarrier.car_getheader _ _ _ _ _ _ result) (ZtKeepQ.igetheader_carq _ _ _ _ _ _ result) (ZtKeepQ.igetheader_carw _ _ _ _ _ _ result) cars).
Qed.
Lemma sizes (b:bool) (n:N) :
 (forall l,HeaderGrantViewA.data b n=Some l -> Z.of_nat (length l)=HeaderGrantViewA.cap b n) /\
 ((b=true -> 0<HeaderGrantViewA.cap b n) -> ZiHdKept.bfit (HeaderGrantViewA.data b n) (HeaderGrantViewA.cap b n)).
Proof.
 destruct b;cbn [HeaderGrantViewA.data HeaderGrantViewA.cap ZiHdKept.bfit];[|split;[discriminate|auto]].
 rewrite repeatN_repeat. split;[intros l eq;injection eq as <-;rewrite repeat_length;lia|intros pos;specialize (pos eq_refl);rewrite repeat_length;lia].
Qed.
