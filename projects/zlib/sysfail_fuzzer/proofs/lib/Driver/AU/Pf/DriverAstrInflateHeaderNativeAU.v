(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderAccountingAU DriverAstrInflateHeaderCallFrameAU DriverAstrInflateHeaderFiledAU DriverAstrInflateHeaderInvokeAU DriverAstrInflateHeaderPhysicalAU DriverAstrInflateHeaderPreparedAU DriverAstrInflateHeaderRefileAU DriverAstrInflateHeaderSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderSiteAU DriverAstrInflateHeaderPhysicalAU DriverAstrInflateHeaderCallFrameAU HeaderCellsA DriverAstrInflateHeaderInvokeAU HeaderModelA DriverAstrInflateHeaderPreparedAU HeaderRegisterA HeaderBufferTableA HeaderGrantViewA DriverAstrInflateHeaderRefileAU DriverAstrInflateHeaderAccountingAU DriverAstrInflateHeaderFiledAU HeaderHeapA DriverAstrDeflateNewFrameAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderStoredTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ighStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib DslZlibS. Import ListNotations.
Local Open Scope Z_scope.
Local Lemma header_return : MState.ret_pc (wz header_ret)=wz header_ret.
Proof. apply MState.ret_pc_even;vm_compute;intuition congruence. Qed.
Section Operation.
Context {rc:runConstT}.
Lemma native resv : DriverAstrInflateHeaderSiteAU.native_site resv.
Proof.
 intros Q F FB R d0 d s m sv i hn z st pv hb pe pn pc me mn mc k em nm cm e n co h rcw t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx fields (room & gz & mf & di) kb f0 vm88 header emx nmx cmx ep ea np na cp ca finish.
 assert (eqh:h=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRegisterA.header e n co em nm cm) by (rewrite header,emx,nmx,cmx;reflexivity). clear header;subst h.
 set (h:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRegisterA.header e n co em nm cm). set (id:=zt_next_hid(d_t d)). set (d1:=DriverAstrInflateHeaderPreparedAU.d1 d h). set (d2:=DriverAstrInflateHeaderPreparedAU.d2 d h).
 destruct (DriverAstrInflateHeaderPreparedAU.ready resv F FB R d s m sv i hn z st pv hb pe pn pc me mn mc e n co em nm cm ctx fields ep ea emx np na nmx cp ca cmx)
 as (c & p & pre & tail & lb & er & HA & opened & source & fp & stream & pin & idpos & meb & mnb & mcb & ope & opn & opc & table & nh & nb & epos & npos & cpos).
 set (G:=arm_ctxA F FB) in *. set (la:=pre++(p,hb-16,96)::tail) in *.
 pose proof ctx as (ok & top & fake & len & _). pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 pose proof (DriverAstrInflateHeaderPhysicalAU.stored F FB R d s m sv i hn z st pv hb pe pn pc me mn mc ok top fields) as struct.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA _ _ _ struct 14 _ _ eq_refl) as done.
 change (rw_cells psegsAUS m (hb+72) [C4(wz 0)]) in done.
 pose proof (DriverAstrInflateHeaderCallFrameAU.frames resv F FB R d s m sv i hn z st pv hb pe pn pc me mn mc ctx fields) as (((lo & mid & df) & c72 & c80 & c112) & fk).
 pose proof source as (pvpos & _ & small & hnrange & slot & ptr). pose proof opened as (_ & _ & _ & _ & _ & heap & lr & _).
 assert (himg:AddrAUS.img_hi<=hb).
 { assert (live:In (to_ablock(p,hb-16,96)) (LBa G la lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold la;apply in_or_app;right;now left).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live) as (lb0 & _);change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=hb-16) in lb0;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;lia. }
 assert (di2:dinv d2) by (apply GzipModel.dinv_set_target,GzipModel.dinv_set_target;exact di).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.sizes e em) as (esz & efit). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.sizes n nm) as (nsz & nfit). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.sizes co cm) as (csz & cfit).
 assert (fits:ZiHdKept.hfit h) by (split;[apply efit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap;now rewrite <-emx|split;[apply nfit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap;now rewrite <-nmx|apply cfit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap;now rewrite <-cmx]]).
 assert (lookup:hd_lookup (zt_heads (d_t d2)) id=h) by (change (hd_lookup (zt_heads (d_t d1)) id=h);rewrite table;now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderBufferTableA.hd_lookup_snocA).
 assert (viewkey:In id (map fst (zt_ibufs (d_t d2)))) by apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderStoredTableAU.ib_update_has_keyR.
 assert (base_inv:MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI G R d2 s m c) by (apply MemInvAc_iff;now exists la,lb,er).
 eapply ExecF.evtF_cut.
 - eapply (DriverAstrInflateHeaderInvokeAU.enter F FB R s m p pre tail lb hb d c er HA i hn z st pv h resv sv ctx fp opened source stream pin idpos done);exact f0.
 - intros ms native. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ighStmt.igh_postA in native. fold id h in native.
   destruct (InflateApi2.inflateGetHeader_m st id h) as [[st' r] h'] eqn:result.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.effects e n co em nm cm st id st' r h' result) as [-> [ifok iferr]].
   destruct native as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fr' & fc' & mx & back & f' & heapx & mi & rt & stk & sh & keep & range & sr & same & dok & derror).
   change (d_blocks d2) with (d_blocks d) in sr,keep. pose proof ok as (_ & floor & depth & up & ceiling & _ & _ & topmem & _). unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
   assert (us:bv_unsigned(wz(ac_s1 F))=ac_s1 F) by (apply MState.unsigned_lit;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
   rewrite us in stk,keep.
   assert (done':rw_cells psegsAUS mx (hb+72) [C4(wz 0)]) by (destruct (Z.eq_dec r Z_OK) as [yes|no];[exact (dok yes)|exact (proj2 (derror no))]).
   pose proof (proj1 lr) as (_ & _ & _ & _ & _ & _ & hlen & _ & _ & zi & _).
   assert (entry:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA (d_t d2) {|h_kind:=K_INF;h_p:=Some(ZO_inf z st');h_n:=hn|}).
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.slot_ok d2 z st st' h r id hn zi);[exists (N.to_nat i);split;[change (length (d_h d2)=16%nat) in hlen;rewrite hlen;lia|rewrite <-nthN_nth;exact slot]|exact viewkey|exact lookup|exact fits|exact result|exact ifok|exact iferr]. }
   destruct (DriverAstrInflateHeaderRefileAU.refile G R d2 s m mx c la lb er HA i hn pv hb (ac_s1 F) z st st' site
     ltac:(change (ac_lo F<=ac_s1 F);lia) ltac:(change (ac_s1 F<=ac_sp F);lia) opened di2 small slot ptr himg done done' keep heapx mi rt stk sr same entry) as (closed & di' & pres & above).
   set (final:=sd_h d2 (set_nthN i (d_h d2) {|h_kind:=K_INF;h_p:=Some(ZO_inf z st');h_n:=hn|})) in *.
   assert (later:DriverAstrDeflateNewFrameAU.above F m mx).
   { intros b cs low high data. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA;[exact data|]. intros x rx ix;exact (proj1 (above x ltac:(lia))). }
   destruct (DriverAstrDeflateNewFrameAU.keep F FB R d2 s m mx c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) lo mid sv ok top fake len base_inv df fk later pres) as (dfx & fkx & pr).
   assert (at112:rw_cells psegsAUS mx (ac_s1 F+112) [C8(wz hn)]) by (apply later;[lia|cbn;lia|exact c112]).
   apply finish. exists r,fc',mx,id,d1,d2,d2,final,st',h.
   split.
   + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ret18. exists (wz header_ret),t0',t1',t2',a1',a2',a3',a4',a5',a6',a7',t3',t4',t5',t6',fr'.
     rewrite back. unfold arm_regsSAU. now rewrite header_return.
   + split;[exact f'|]. split;[exact range|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact result|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderModelA.put|]. split;[reflexivity|].
     split;[exact mi|]. split;[exact at112|]. split;[eapply ExecF.rng_sub';[exact (proj1 fp)|];lia|]. split;[exact hnrange|]. split;[apply later;[lia|cbn;lia|exact vm88]|]. split;[eapply ExecF.rng_sub';[exact (proj1 fp)|];lia|].
     split;[|split;[exact pr|]]. 2:{ split;[exact room|split;[exact gz|split;[destruct mf;constructor;assumption|exact di']]]. }
     exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA),c. split;[exact (DriverAstrStreamLawsAU.fixed_frame HA)|].
     split;[exact (DriverAstrStreamLawsAU.fixed_vm HA)|]. split;[intros ? ? ? ? ? [fixed buffer];split;[now exists HA|exact buffer]|].
     split.
     * change (DriverAstrInflateHeaderFiledAU.complete (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) final hb pe pn pc me mn mc id).
       rewrite emx,nmx,cmx. eapply (DriverAstrInflateHeaderAccountingAU.finish final HA id hb pe pn pc h idpos pin lookup).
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
End Operation.
