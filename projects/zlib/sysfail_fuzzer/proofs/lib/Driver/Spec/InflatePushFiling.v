(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateHead InflateInvCall InflateCarDef
  InflateCarReq InflateCarInflate InflateCarTabs InflateTabsCall InflateW0Frame DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepI ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infpush_lib.
Import ListNotations. Local Open Scope Z_scope.

Section Model.
Context {ptr St:Type} (d:dstate ptr zt zobj) (slot:N) (z:zstrm) (st:inflate_state)
  (input:list Z) (cap flush:Z) (hooks:zhooks St) (g:St) (st':inflate_state) (zr:ZRet) (hd':gz_header) (g':St).
Let id := is_head st.
Let hd := DslZlib.hd_lookup (zt_heads (d_t d)) id.
Let entry := nthN slot (d_h d) h_empty.
Let filed := InflatePushResult.file d slot (h_n entry) (zr_strm zr) st' id hd'.

Theorem filed_result :
  ZtInvU.ztinv d -> (N.to_nat slot<length (d_h d))%nat -> h_p entry=Some (ZO_inf z st) ->
  InflateInvCall.zcall_ok (mkZCall input cap z) -> zlength input<=8192 ->
  InflateHead.inflate_hm ivar_16 hooks st (mkZCall input cap z) flush hd g=Prog.MRet (((st',zr),hd'),g') ->
  (id<>0 -> ZiHdKept.hshort hd') ->
  ZtInvU.ztinv filed /\
  (id<>0 -> ZiHdKept.hbufs_kept hd hd' /\ ZiHdKept.hfit hd').
Proof.
  intros invariant bound payload valid staged run short.
  

  set (plain:=RSimD.dmap (fun _:ptr=>((0%N,0),0):ProgDeps.bptr) d).
  assert (old:ZtInvU.ztinv plain) by exact invariant.
  pose proof (LibRepP.ztinv_slot plain (N.to_nat slot) old bound) as slot_ok.
  unfold entry in payload;rewrite nthN_nth in payload.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok (d_t d)
    (nth (N.to_nat slot) (d_h d) h_empty)) in slot_ok.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok in slot_ok.
  rewrite payload in slot_ok. destruct slot_ok as (optional & car & request & wrap).
  assert (extent:zlength (zc_input (mkZCall input cap z))+4<2^32) by (change (zlength input+4<2^32);lia).
  pose proof (InflateCarInflate.car_inflate ivar_16 _ _ _ _ _ _ _ _ eq_refl valid extent run car) as car'.
  pose proof (ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ run request) as request'.
  pose proof (InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _ run eq_refl car (proj1 (proj2 (proj2 wrap)))) as window.
  pose proof (@InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _ _ run
    (proj1 (InflateCarTabs.cart_tabs _) (proj2 (proj2 (proj2 wrap))))) as tabs.
  pose proof (ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ run window (proj2 (InflateCarTabs.cart_tabs _) tabs) wrap) as wrap'.
  pose proof (ZtKeepI.ihm_head _ _ _ _ _ _ _ _ _ _ _ _ run) as same_id.
  assert (headers:id<>0 -> ZiHdKept.hbufs_kept hd hd' /\ ZiHdKept.hfit hd').
  { intro nonzero. destruct optional as [zero|[_ fit]];[contradiction|].
    pose proof (ZiHdKept.inflate_hm_bufs_kept _ _ _ _ _ _ _ _ _ _ run fit (short nonzero)) as kept.
    exact (conj kept (P_infpush_lib.hfit_bufs_kept20 _ _ fit kept)). }
  split;[|exact headers]. unfold filed,InflatePushResult.file,InflatePushResult.synchronize.
  destruct (Z.eqb_spec id 0) as [zero|nonzero];rewrite set_nthN_set_nth.
  - apply (LibRepP.ztinv_set plain (N.to_nat slot) _ old). split;[left;now rewrite same_id|].
    exact (conj car' (conj request' wrap')).
  - destruct optional as [zero|[view fit]];[contradiction|].
    pose proof (proj2 (headers nonzero)) as fit'.
    set (t:=d_t plain). set (t1:=zt_set_heads t (DslZlib.hd_update (zt_heads t) id hd')).
    set (b:=DslZlib.ib_sync (DslZlib.ib_lookup (zt_ibufs t1) id) hd').
    pose proof (LibRepP.ztinv_head_put plain id hd' old view fit') as first.
    assert (head:In id (map fst (zt_heads t1))).
    { apply LibRepP.zi_hd_update_ids_in. apply (LibRepP.zi_view_head t (proj1 (proj2 old)));exact view. }
    pose proof old as (_ & _ & _ & _ & _ & _ & _ & [disjoint _] & _).
    pose proof (LibRepP.ztinv_ibuf_put (sd_t plain t1) id b first head
      ltac:(intros e zs ds member obj eq_id;apply (disjoint e zs ds member obj);now rewrite eq_id)) as updated.
    apply (LibRepP.ztinv_set (sd_t (sd_t plain t1) (zt_set_ibufs t1 (DslZlib.ib_update (zt_ibufs t1) id b)))
      (N.to_nat slot) _ updated).
    split;[|exact (conj car' (conj request' wrap'))]. right;rewrite same_id. split.
    + apply LibRepP.zi_ib_update_keys_in;exact view.
    + change (ZiHdKept.hfit (DslZlib.hd_lookup (DslZlib.hd_update (zt_heads t) id hd') id)).
      now rewrite LibRepP.zi_hd_lookup_same.
Qed.
End Model.

 
Lemma filed_dinv (d:dstate AsanCtrl.aptr zt zobj) slot z st id hd :
  ArmSpecSA.dinv d -> (N.to_nat slot<length (d_h d))%nat ->
  ArmSpecSA.dinv (InflatePushResult.file d slot (h_n (nthN slot (d_h d) h_empty)) z st id hd).
Proof.
  intros driver room. pose proof (ArmSpecSA.di_wf _ driver) as wf.
  pose proof (VmRepA.vw_h _ wf) as handles.
  assert (room_n:0<=h_n (nthN slot (d_h d) h_empty)<2^64).
  { rewrite nthN_nth. assert (hit:In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by now apply nth_In.
    exact (proj2 (proj1 (Forall_forall _ _) handles _ hit)). }
  unfold InflatePushResult.file. set (dx:=InflatePushResult.synchronize d id hd).
  assert (dx_ok:ArmSpecSA.dinv dx).
  { unfold dx,InflatePushResult.synchronize. destruct (id=?0);[exact driver|].
    destruct driver as [well live arena empty bytes ids]. constructor;cbn;try assumption.
    destruct well;constructor;cbn;assumption. }
  pose proof (ArmSpecSA.di_wf _ dx_ok) as dx_wf.
  apply SpinePureSA.dinv_set_h;[exact dx_ok|rewrite length_set_nthN;exact (VmRepA.vw_h_len _ dx_wf)|..];
    rewrite set_nthN_set_nth;apply SpinePureSA.Forall_set_nth.
  - exact (VmRepA.vw_h _ dx_wf).
  - split;[change (0<=4<=64);lia|exact room_n].
  - exact (ArmSpecSA.di_h0 _ dx_ok).
  - cbn;discriminate.
  - exact (ArmSpecSA.di_bytes _ dx_ok).
  - intros bs [impossible|impossible];discriminate.
Qed.
