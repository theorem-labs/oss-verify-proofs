(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushNativeA DeflateParamsAfterA DeflateParamsBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Import ListNotations. Local Open Scope Z_scope.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushNativeA.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateParamsAfterA.
Section Window.
Context {rc:runConstT} (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
 (er:word) (HA:Z->option Z) (slot:N) (hn pv si so oc sp:Z) (bytes:list Z) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let L:=Native.R.bmapA (d_blocks d) LBL.
Let W:=A.writes F d LBL pv so oc sp ds.
Hypothesis result:Native.effects F R d s m LA LBL HA pv si so oc bytes ds ds' zr sp m'.
Lemma modifications : ac_lo F+Native.Foot.DEFL_STACK_A<=sp -> munch W m m' /\ wmono psegsAUS m m'.
Proof.
 intros depth. destruct result as (changed & _ & grown & _). split;[|exact (ShadowKitA.wmono_grow psegsAUS m m' grown)].
 intros x outside0. apply changed. intro hit.
 destruct (A10_topDA.outside_app_inv10 _ _ _ outside0) as [spans stack]. destruct (A10_topDA.outside_app_inv10 _ _ _ spans) as [memory fake].
 destruct (A10_topDA.outside_app_inv10 _ _ _ memory) as [stream outp].
 cbn [outside] in stack,outp;unfold Native.P.fake_ivlsA in fake;cbn [outside] in fake.
 destruct (A10_topDA.in_franges_app10 _ _ _ hit) as [inside|other];[exact (A10_topDA.strm_out10 L pv ds _ stream inside)|].
 cbn [app MemRel.in_franges] in other. unfold Native.Frame.fake_out in other;cbn [MemRel.in_franges] in other.
 destruct other as [inside|[inside|[inside|[inside|[]]]]];lia.
Qed.
Lemma frame : actx_siteA F -> Native.H.MemInvAo LR HP AI F R d s m c LA LBL er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA m d (pws c) LA LBL ->
 (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} -> nthN slot (pws c) 0=pv ->
 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 -> ac_lo F+Native.Foot.DEFL_STACK_A<=sp<=ac_sp F ->
 presFA AI F (winVA F) m m' /\ (forall a,sp<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a)) /\
 (forall a,0<=a<2^64 -> Native.I.aclient_addr (Native.I.aci AI) (Native.H.LBa F LA LBL) sp a ->
 ~A.K.touched L pv ds so oc a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Proof.
 intros site opened lib small held ptr pos saved cap depth. destruct (modifications (proj1 depth)) as [changed mono].
 pose proof result as (_ & kept & _ & _ & _ & _ & _ & heap' & _).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _). pose proof lib as (_ & (_ & slots) & _).
 pose proof (slots (N.to_nat slot) ltac:(lia)) as slotrep;rewrite <-!KitFacts.nthN_nth,held,ptr in slotrep.
 destruct slotrep as (_ & _ & (b & live & low & high) & _).
 assert (base:ab3_addr b+16<=pv) by lia. assert (span:pv+112<=ab3_addr b+ab3_size b) by lia.
 pose proof (Native.H.In_lib_arenaA _ _ (LibRepAP.pay_arenaA_sub _ _ live)) as placed.
 destruct (DeflateParamsBufferA.buffer F R d s m c LA LBL er so oc opened pos saved cap) as (op & junk & tail & scratch & _).
 assert (stack:ac_lo F<=sp<=ac_sp F) by (change Native.Foot.DEFL_STACK_A with 45056 in depth;lia).
 split;[eapply (A.frame F R d s m m' LA LBL pv so oc sp ds b op);eassumption|].
 split;[eapply (A.real_stack F R d s m m' LA LBL pv so oc sp ds b op);eassumption|].
 eapply (A.kept F R d s m m' LA LBL pv so oc sp ds);eassumption.
Qed.
End Window.
