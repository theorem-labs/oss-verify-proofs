(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushSpillsA PushNativeA DeflateParamsBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpKitSA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushNativeA.
Module Saved:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushSpillsA. Module Heap:=Native.H.
Definition fields m pv inp outp (bytes:list Z) cap zr:=
 Native.Cursors.zs_cursorsA m pv (inp+zr_consumed zr) (zlength bytes-zr_consumed zr) (outp+zlength(zr_output zr)) (Z.of_N cap-zlength(zr_output zr)) /\
 rw_cells psegsAS m outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr))] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz outp)].
Section Return.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (dst mr mx:mem) (c:vmc) (la lbl:list(aptrA*Z*Z)) (er:word) (ha:Z->option Z).
Context (slot:N) (hn pv inp outp:Z) (bs:list Z) (cap:N) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let out:=zr_output zr.
Lemma marked : actx_siteA G -> ac_lo G<=sp-16 -> Heap.MemInvAo LR HP AI G R d s dst c la lbl er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH ha dst d (pws c) la lbl -> (slot<16)%N ->
 nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} -> nthN slot (pws c) 0=pv ->
 0<outp<2^64 -> rw_cells psegsAS dst AddrAS.d_sc_out [C8 (wz outp)] -> 0<=count<=16384 ->
 Native.effects G R d s dst la lbl ha pv inp outp count bs ds ds' zr sp mr ->
 rw_cells psegsAS mr AddrAS.d_sc_out [C8 (wz outp)] -> munch [(v+24*Z.of_N slot+208,v+24*Z.of_N slot+216)] mr mx -> wmono psegsAS mr mx ->
 fields mx pv inp outp bs cap zr.
Proof.
 intros site floor opened lib small held ptr positive global capacity effects global' changed mono.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _). pose proof lib as (_ & (_ & slots) & _).
 pose proof (slots (N.to_nat slot) ltac:(lia)) as entry;rewrite <-!KitFacts.nthN_nth,held,ptr in entry.
 destruct entry as (_ & _ & (b & member & base & extent) & _).
 assert (inside:In b (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact member).
 pose proof (Saved.marked_block F slot G R s la lbl dst b site eq_refl heap inside floor small) as stream.
 destruct (DeflateParamsBufferA.buffer G R d s dst c la lbl er outp count opened positive global capacity) as (op & _ & _ & scratch & _).
 assert (buf:In (op,outp-16,16400) (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;now apply Heap.In_scr_tailA).
 pose proof (Saved.marked_block F slot G R s la lbl dst _ site eq_refl heap buf floor small) as out_region.
 change (disjoint_from [(v+24*Z.of_N slot+208,v+24*Z.of_N slot+216)] (outp-16) 16400) in out_region.
 pose proof effects as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao) & (junk & output) & consumed & volume & typed).
 apply (proj1 (ABytes.rw_cells_app _ _ _ [CB (length out) (Stdio.to_bytes out)] [_])) in output as [bytes _].
 assert (amount:0<=zlength out<=16384) by (unfold out,zlength in *;lia).
 unfold fields;split;[split;[|split;[|split]]|split].
 all: eapply rw_cells_transport;[first [exact ni|exact ai|exact no|exact ao|exact bytes|exact global']|exact changed|exact mono|].
 all: first [eapply (ASpKitSA.disjoint_from_sub _ (ab3_addr b) (ab3_size b));[exact stream|cbn;lia|cbn;lia]
   |eapply (ASpKitSA.disjoint_from_sub _ (outp-16) 16400);[exact out_region|lia|change (outp+Z.of_nat(length out+0)<=outp-16+16400);rewrite Nat.add_0_r;change (outp+zlength out<=outp-16+16400);lia]
   |pose proof site as (_ & atop & _);assert (image:AddrAS.img_hi<=v) by (change (AddrAS.img_hi<=V_A G);unfold actx_siteA in site;tauto);
    assert (pos:AddrAS.d_sc_out+8<=AddrAS.img_hi) by (vm_compute;easy);pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;cbn [disjoint_from cells_size csize];intuition lia].
Qed.
End Return.
