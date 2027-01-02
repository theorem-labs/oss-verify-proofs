(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require HeaderOperationA HeaderPhysicalA HeaderCallFrameA HeaderCellsA HeaderInvokeA HeaderModelA HeaderPreparedA HeaderRegisterA HeaderBufferTableA HeaderGrantViewA HeaderRefileA HeaderAccountingA HeaderFiledA HeaderHeapA DeflateNewFrameA SA_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP LibRepIhdrpA ArmFrameKitSA LibLawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ighStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib DslZlibS. Import ListNotations.
Local Open Scope Z_scope.
Local Lemma header_return : MState.ret_pc (wz SA18_RET_IGH)=wz SA18_RET_IGH.
Proof. apply MState.ret_pc_even;vm_compute;intuition congruence. Qed.
Section Operation.
Context {rc:runConstT}.
Lemma native resv : HeaderOperationA.native_site resv.
Proof.
 intros Q F FB R d0 d s m sv i hn z st pv hb pe pn pc me mn mc k em nm cm e n co h rcw t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx fields (room & gz & mf & di) kb f0 header emx nmx cmx ep ea np na cp ca finish.
 assert (eqh:h=HeaderRegisterA.header e n co em nm cm) by (rewrite header,emx,nmx,cmx;reflexivity). clear header;subst h.
 set (h:=HeaderRegisterA.header e n co em nm cm). set (id:=zt_next_hid(d_t d)). set (d1:=HeaderPreparedA.d1 d h). set (d2:=HeaderPreparedA.d2 d h).
 destruct (HeaderPreparedA.ready resv F FB R d s m sv i hn z st pv hb pe pn pc me mn mc e n co em nm cm ctx fields ep ea emx np na nmx cp ca cmx)
 as (c & p & pre & tail & lb & er & HA & opened & source & fp & stream & pin & idpos & meb & mnb & mcb & ope & opn & opc & table & nh & nb & epos & npos & cpos).
 set (G:=arm_ctxA F FB) in *. set (la:=pre++(p,hb-16,96)::tail) in *.
 pose proof ctx as (ok & top & fake & len & _). pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 pose proof (HeaderPhysicalA.stored F FB R d s m sv i hn z st pv hb pe pn pc me mn mc ok top fields) as struct.
 pose proof (HeaderCellsA.rw_cells_atA _ _ _ struct 14 _ _ eq_refl) as done.
 change (rw_cells psegsAS m (hb+72) [C4(wz 0)]) in done.
 pose proof (HeaderCallFrameA.frames resv F FB R d s m sv i hn z st pv hb pe pn pc me mn mc ctx fields) as (((lo & mid & df) & c72 & c80 & c112) & fk).
 pose proof source as (pvpos & _ & small & hnrange & slot & ptr). pose proof opened as (_ & _ & _ & _ & _ & heap & lr & _).
 assert (himg:AddrAS.img_hi<=hb).
 { assert (live:In (to_ablock(p,hb-16,96)) (LBa G la lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold la;apply in_or_app;right;now left).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live) as (lb0 & _);change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI<=hb-16) in lb0;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *;lia. }
 assert (di2:dinv d2) by (apply GzipModel.dinv_set_target,GzipModel.dinv_set_target;exact di).
 pose proof (HeaderModelA.sizes e em) as (esz & efit). pose proof (HeaderModelA.sizes n nm) as (nsz & nfit). pose proof (HeaderModelA.sizes co cm) as (csz & cfit).
 assert (fits:ZiHdKept.hfit h) by (split;[apply efit;unfold HeaderGrantViewA.cap;now rewrite <-emx|split;[apply nfit;unfold HeaderGrantViewA.cap;now rewrite <-nmx|apply cfit;unfold HeaderGrantViewA.cap;now rewrite <-cmx]]).
 assert (lookup:hd_lookup (zt_heads (d_t d2)) id=h) by (change (hd_lookup (zt_heads (d_t d1)) id=h);rewrite table;now apply HeaderBufferTableA.hd_lookup_snocA).
 assert (viewkey:In id (map fst (zt_ibufs (d_t d2)))) by apply LibRepIhdrpA.ib_update_has_keyR.
 assert (base_inv:MemInvAc (LibRepFullA.librepFullAH HA) HP AI G R d2 s m c) by (apply MemInvAc_iff;now exists la,lb,er).
 eapply ExecF.evtF_cut.
 - eapply (HeaderInvokeA.enter F FB R s m p pre tail lb hb d c er HA i hn z st pv h resv sv ctx fp opened source stream pin idpos done);exact f0.
 - intros ms native. unfold A_ighStmt.igh_postA in native. fold id h in native.
   destruct (InflateApi2.inflateGetHeader_m st id h) as [[st' r] h'] eqn:result.
   destruct (HeaderModelA.effects e n co em nm cm st id st' r h' result) as [-> [ifok iferr]].
   destruct native as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fr' & fc' & mx & back & f' & heapx & mi & rt & stk & sh & keep & range & sr & same & dok & derror).
   change (d_blocks d2) with (d_blocks d) in sr,keep. pose proof ok as (_ & floor & depth & up & ceiling & _ & _ & topmem & _). unfold ARM_STACK_A,SA_DS_FRAME in top,depth.
   assert (us:bv_unsigned(wz(ac_s1 F))=ac_s1 F) by (apply MState.unsigned_lit;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
   rewrite us in stk,keep.
   assert (done':rw_cells psegsAS mx (hb+72) [C4(wz 0)]) by (destruct (Z.eq_dec r Z_OK) as [yes|no];[exact (dok yes)|exact (proj2 (derror no))]).
   pose proof lr as (_ & _ & _ & _ & _ & _ & hlen & _ & _ & zi & _).
   assert (entry:LibRepA.zt_slot_okA (d_t d2) {|h_kind:=K_INF;h_p:=Some(ZO_inf z st');h_n:=hn|}).
   { eapply (HeaderModelA.slot_ok d2 z st st' h r id hn zi);[exists (N.to_nat i);split;[change (length (d_h d2)=16%nat) in hlen;rewrite hlen;lia|rewrite <-nthN_nth;exact slot]|exact viewkey|exact lookup|exact fits|exact result|exact ifok|exact iferr]. }
   destruct (HeaderRefileA.refile G R d2 s m mx c la lb er HA i hn pv hb (ac_s1 F) z st st' site
     ltac:(change (ac_lo F<=ac_s1 F);lia) ltac:(change (ac_s1 F<=ac_sp F);lia) opened di2 small slot ptr himg done done' keep heapx mi rt stk sr same entry) as (closed & di' & pres & above).
   set (final:=sd_h d2 (set_nthN i (d_h d2) {|h_kind:=K_INF;h_p:=Some(ZO_inf z st');h_n:=hn|})) in *.
   assert (later:DeflateNewFrameA.above F m mx).
   { intros b cs low high data. eapply LibRepAP.rw_cells_keepA;[exact data|]. intros x rx ix;exact (proj1 (above x ltac:(lia))). }
   destruct (DeflateNewFrameA.keep F FB R d2 s m mx c (LibRepFullA.librepFullAH HA) lo mid sv ok top fake len base_inv df fk later pres) as (dfx & fkx & pr).
   assert (at112:rw_cells psegsAS mx (ac_s1 F+112) [C8(wz hn)]) by (apply later;[lia|cbn;lia|exact c112]).
   apply finish. exists r,fc',mx,id,d1,d2,d2,final,st',h.
   split.
   + unfold SA_A18_proof.ret18. exists (wz SA18_RET_IGH),t0',t1',t2',a1',a2',a3',a4',a5',a6',a7',t3',t4',t5',t6',fr'.
     rewrite back. unfold arm_regsSA. now rewrite header_return.
   + split;[exact f'|]. split;[exact range|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact result|]. split;[apply HeaderModelA.put|]. split;[reflexivity|].
     split;[exact mi|]. split;[exact at112|]. split;[eapply ExecF.rng_sub';[exact (proj1 fp)|];lia|]. split;[exact hnrange|].
     split;[|split;[exact pr|]]. 2:{ split;[exact room|split;[exact gz|split;[destruct mf;constructor;assumption|exact di']]]. }
     exists (LibRepFullA.librepFullAH HA),c. split;[exact (LibLawsGlueA.LR_FRAME_lawA_of _ _ (LibRepFullA.lib_lawsAH_full HA))|].
     split;[exact (LibLawsGlueA.LR_VM_lawA_of _ _ (LibRepFullA.lib_lawsAH_full HA))|]. split;[intros ? ? ? ? ? L;now exists HA|].
     split.
     * change (HeaderFiledA.complete (LibRepFullA.librepFullAH HA) final hb pe pn pc me mn mc id).
       rewrite emx,nmx,cmx. eapply (HeaderAccountingA.finish final HA id hb pe pn pc h idpos pin lookup).
       -- change (In id (map fst (zt_heads(d_t d1))));rewrite table,map_app;apply in_or_app;right;now left.
       -- eexists;reflexivity.
       -- exact ope.
       -- exact opn.
       -- exact opc.
       -- exact esz.
       -- exact nsz.
       -- exact csz.
     * split;[lia|split;[lia|split;[lia|]]]. split;[exact fp|]. split;[exact closed|]. split;[|exact fkx].
       split;[now exists lo,mid|]. split;[apply later;[lia|cbn;lia|exact c72]|]. split;[apply later;[lia|cbn;lia|exact c80]|exact at112].
Qed.
Theorem operation_18 resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverCloseSiteA.close_spec resv ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.operation resv 18%N.
Proof. intro close;exact (HeaderOperationA.operation_18_from_header resv close (native resv)). Qed.
End Operation.
