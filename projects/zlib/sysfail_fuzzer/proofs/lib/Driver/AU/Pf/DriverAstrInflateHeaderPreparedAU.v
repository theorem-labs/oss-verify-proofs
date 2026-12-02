(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderMemStateAU DriverAstrInflateHeaderPhysicalAU DriverAstrInflateHeaderScopeAU DriverAstrInflateHeaderWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU HeaderGrantViewA HeaderRangesA HeaderRegisterA HeaderBufferTableA DriverAstrInflateHeaderPhysicalAU DriverAstrInflateHeaderWritesAU DriverAstrInflateHeaderMemStateAU DriverAstrInflateHeaderScopeAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block:=(aptrA*Z*Z)%type.
Definition view_of h:={|ib_extra:=gzh_extra h;ib_name:=gzh_name h;ib_comm:=gzh_comment h|}.
Definition d1 (d:DS) h:=sd_t d (snd (zt_new_head (d_t d) h)).
Definition d2 (d:DS) h:=let d':=d1 d h in let t:=d_t d' in
 sd_t d' (zt_set_ibufs t (ib_update (zt_ibufs t) (zt_next_hid (d_t d)) (view_of h))).
Section Prepare.
Context {rc:runConstT}.
Lemma change_model F R s m c LA lb er d h HA :
 MemInvAo DriverAstrInflateHeaderMemStateAU.bare HP AI F R d s m c LA lb er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA m (d2 d h) (pws c) LA lb ->
 MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI F R (d2 d h) s m c LA lb er.
Proof.
 intros (vat & rel & wf & chain & scratch & heap & _ & ef & rest) new.
 unfold MemInvAo;split;[exact vat|]. split;[apply SA_A28_proof.vm_rel_sd_t28A,SA_A28_proof.vm_rel_sd_t28A;exact rel|].
 split;[apply SA_A28_proof.vm_wf_sd_t28A,SA_A28_proof.vm_wf_sd_t28A;exact wf|].
 split;[exact chain|]. split;[exact scratch|]. split;[exact heap|]. split;[exact new|]. exact (conj ef rest).
Qed.
Lemma ready resv F FB R (d:DS) s mx sv slot hn z st pv hb pe pn pc me mn mc e n co em nm cm :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv F FB sv ->
 DriverAstrInflateHeaderFieldsAU.filled F FB R d s mx sv slot hn z st pv hb pe pn pc me mn mc ->
 (e=true -> 0<pe<2^64) -> (e=false -> pe=0) -> me=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap e em ->
 (n=true -> 0<pn<2^64) -> (n=false -> pn=0) -> mn=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap n nm ->
 (co=true -> 0<pc<2^64) -> (co=false -> pc=0) -> mc=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.cap co cm ->
 let h:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRegisterA.header e n co em nm cm in let id:=zt_next_hid (d_t d) in
 exists (c:vmc) (p:aptrA) (pre tail LBL:list block) er HA,
 let LA:=pre++(p,hb-16,96)::tail in
 MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI (arm_ctxA F FB) R (d2 d h) s mx c LA LBL er /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.src18 d c slot hn z st pv (wz hn) /\ fpA F R /\
 (exists b, In b tail /\ ab3_addr b+16=pv /\ 112+16<=ab3_size b) /\
 HA id=Some hb /\ 0<id /\ 0<=me<=256 /\ 0<=mn<=256 /\ 0<=mc<=256 /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA id 1) (gzh_extra h) pe /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA id 2) (gzh_name h) pn /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA id 3) (gzh_comment h) pc /\
 zt_heads (d_t (d1 d h))=zt_heads (d_t d)++[(id,h)] /\ ~In id (map fst (zt_heads (d_t d))) /\ ~In id (map fst (zt_ibufs (d_t d))) /\ (e=true -> 0<me) /\ (n=true -> 0<mn) /\ (co=true -> 0<mc).
Proof.
 intros (ctx & top & fake & len & _) fields ep ea ev np na nv cp ca cv h id.
 pose proof fields as (m & ez & nz & cz & start & emx & nmx & cmx & mu & mono & valid & _).
 destruct start as (c & p & pre & tail & lb & er & w72 & before & track & zero & opened & original & mapped & eh & et & eb & source & fp & _).
 set (G:=arm_ctxA F FB) in *. set (prefix:=pre++[(p,hb-16,96)]).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (DriverAstrInflateHeaderWritesAU.baseline F FB R s m mx p hb pre tail lb ctx top heap mu mono before _ original mapped) as [(oldHA & saved) buffer].
 assert (lr:LibRepFullA.librepFullA mx d (pws c) tail lb).
 { exists oldHA. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lrx_vmA _ _ _ _ _ _ _ mx before d);eassumption. }
 pose proof lr as (old & _ & (_ & slots) & _ & _ & _ & L4 & _ & _ & _ & zi & _).
 pose proof (DriverAstrInflateHeaderMemStateAU.reopen F FB R s m mx p hb pre tail lb ctx top site mu mono valid d c er opened L4) as bare.
 pose proof (DriverAstrInflateHeaderWritesAU.heap_after F FB R s m mx p hb pre tail lb ctx top heap mu mono) as hx.
 assert (zeros:DriverAstrInflateHeaderScopeAU.cleared mx pre).
 { eapply (DriverAstrInflateHeaderWritesAU.buffers F FB R s m mx p hb pre tail lb ctx top heap mu mono).
   intros q x sz inside;apply (zero q x sz);apply in_or_app;now left. }
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderGrantViewA.triple mx p hb pre pe pn pc ez nz cz e n co em nm cm track zeros ep ea ltac:(congruence) np na ltac:(congruence) cp ca ltac:(congruence)) as (buf & emax & nmax & cmax & epos & npos & cpos).
 pose proof (DriverAstrInflateHeaderPhysicalAU.stored F FB R d s mx sv slot hn z st pv hb pe pn pc me mn mc ctx top fields) as header.
 rewrite ev,nv,cv in header.
 assert (addr:hb-16+16=hb) by lia.
 assert (list_eq:prefix++tail=pre++(p,hb-16,96)::tail) by (unfold prefix;rewrite <-app_assoc;reflexivity).
 rewrite <-list_eq in hx. rewrite <-addr in header at 1.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRegisterA.from_blocks G R tail lb (pws c) d s mx prefix p (hb-16) e n co em nm cm pe pn pc hx lr site buf header emax nmax cmax)
 as (HA & pin & pos & oe & onm & oc & new & table & freshh & freshb).
 rewrite addr in pin.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderBufferTableA.file_view mx d (pws c) _ _ HA h new zi table freshh freshb) as view.
 rewrite list_eq in view.
 exists c,p,pre,tail,lb,er,HA. cbv zeta. split;[exact (change_model _ _ _ _ _ _ _ _ d h HA bare (conj view buffer))|].
 split;[exact source|]. split;[exact fp|]. split.
 - destruct source as (_ & _ & i16 & _ & nth & ptr). pose proof (slots (N.to_nat slot) ltac:(lia)) as sl.
   rewrite <- !KitFacts.nthN_nth,nth,ptr in sl. destruct sl as (_ & _ & (b & inb & atb & size) & _).
   exists b;split;[exact (HeaderNewTableA.pay_arena_InLA b tail inb)|]. split;[symmetry;exact atb|exact size].
 - rewrite ev,nv,cv. exact (conj pin (conj pos (conj emax (conj nmax (conj cmax (conj oe (conj onm (conj oc (conj table (conj freshh (conj freshb (conj epos (conj npos cpos))))))))))))).
Qed.
End Prepare.
