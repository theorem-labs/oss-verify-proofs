(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushNativeA PushNativeFrameA DeflateParamsAfterA DeflateParamsBufferA.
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
Lemma bands : actx_siteA F -> Native.H.MemInvAo LR HP AI F R d s m c LA LBL er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA m d (pws c) LA LBL ->
 (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} -> nthN slot (pws c) 0=pv ->
 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 -> ac_lo F+Native.Foot.DEFL_STACK_A<=sp<=ac_sp F ->
 pv+112<=sp /\ Forall (fun iv:Z*Z=>AddrAUS.img_hi<=fst iv /\ snd iv<=sp) W.
Proof.
 intros site opened lib small held ptr pos saved cap depth.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _). pose proof lib as (_ & (_ & slots) & _).
 pose proof (slots (N.to_nat slot) ltac:(lia)) as slotrep;rewrite <-!KitFacts.nthN_nth,held,ptr in slotrep.
 destruct slotrep as (_ & _ & (b & live & low & high) & _).
 assert (base:ab3_addr b+16<=pv) by lia. assert (span:pv+112<=ab3_addr b+ab3_size b) by lia.
 pose proof (Native.H.In_lib_arenaA _ _ (LibRepAP.pay_arenaA_sub _ _ live)) as placed.
 destruct (DeflateParamsBufferA.buffer F R d s m c LA LBL er so oc opened pos saved cap) as (op & junk & tail & scratch & _).
 assert (stack:ac_lo F<=sp<=ac_sp F) by (change Native.Foot.DEFL_STACK_A with 45056 in depth;lia).
 split.
 - pose proof (Native.H.blkA_range AI _ _ _ F LA LBL m b heap
       (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl placed))))) as (_ & _ & upper).
   pose proof site as (_ & floor & _);lia.
 - eapply (A.bands F R d s m LA LBL pv so oc sp ds b op);eassumption.
Qed.
Lemma cells : Forall (fun iv:Z*Z=>AddrAUS.img_hi<=fst iv /\ snd iv<=sp) W ->
 ac_lo F+Native.Foot.DEFL_STACK_A<=sp -> forall a cs,
 (a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi \/ sp<=a) ->
 rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs.
Proof.
 intros limits depth a cs bound saved. destruct (PushNativeFrameA.modifications F R d s m m' LA LBL HA pv si so oc sp bytes ds ds' zr result depth) as [changed mono].
 eapply rw_cells_transport;[exact saved|exact changed|exact mono|].
 apply A.D.disj_ofDS. eapply Forall_impl;[|exact limits]. intros iv [lo hi];destruct bound;[left|right];lia.
Qed.
End Window.
