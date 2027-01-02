(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderHeldAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderStringKeepAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderStringKeepAU DriverAstrDefHeaderHeldAU DriverAstrDefHeaderPayloadAU HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU. Module K:= DriverAstrDefHeaderStringKeepAU.
Section String.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(cap:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let blocks:=pre++(key,hb-16,96)::la.
Variables (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:word).
Definition returned val (extra:list(aptrA*Z*Z)) ptr mx :=
 match val with
 | None=>extra=[] /\ ptr=0
 | Some bytes=>exists p a,extra=[(p,a,16+zlength bytes)] /\ ptr=a+16 /\ 0<ptr<2^47 /\
   rw_cells psegsAUS mx ptr [CB (length bytes) (to_bytes bytes)] /\
   Forall (fun x=>0<=x<256) bytes /\ In 0 bytes /\ 1<=zlength bytes<=Z.of_N cap+1
 end.
Lemma buffer val extra ptr mx : (cap<256)%N -> returned val extra ptr mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.obufA extra val ptr mx.
Proof.
 intros small out;destruct val as [bytes|];[|exact out].
 destruct out as (p & a & -> & -> & bound & cells & chars & nul & size).
 exists p,a. split;[reflexivity|]. split;[reflexivity|]. split;[exact cells|]. split;[exact chars|lia].
Qed.
Definition post (result:option(list Z)*DS) sx Rx ms :=
 let '(val,dx):=result in
 exists extra ptr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx cx,
 ms=MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz ptr) a1 a2 a3 a4 a5 a6 a7
  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) fr (MState.ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 frm0 fc /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
 P.owned F FB d0 m0 sv r pv key hb before (extra++pre) la lb er Rx dx sx mx cx /\ returned val extra ptr mx /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) /\
 (forall b a cs,In b blocks -> ab3_addr b<=a -> a+Z.of_nat(cells_size cs)<=ab3_addr b+ab3_size b ->
   rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
Lemma call x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 fr fc :
 B.ctx13 resv F FB sv -> (1<=cap<=4096)%N -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 P.owned F FB d0 m0 sv r pv key hb before pre la lb er R d s m c ->
 implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.cstrSA resv cap d) s post
  (MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz(V_A F)) (wz(Z.of_N cap)) x12 x13 x14 x15 x16 x17
   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_cstr) fc None m (seg_rom psegsAUS)).
Proof.
 intros (ctx & top & fake & len & reserve) limit even f0 held.
 pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & ((lo & mid & frame) & _) & _ & _ & base & _ & mf & di).
 assert (prog:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 base)).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.StringOperationA.framed resv DriverAstrRepAU.rep DriverAstrRepAU.frame DriverAstrRepAU.vm DriverAstrStreamLawsAU.arena G R cap d s m c blocks lb er sp (K.frame FB lo mid sv)).
   all:try first [exact limit|exact site|exact fp|exact opened|exact di|exact prog|exact reserve|exact frame|exact even|exact f0].
   + pose proof (vw_cur _ (di_wf _ di));lia.
   + rewrite K.frame_size by exact len. change (sp+224=ac_sp F);unfold sp,SAU_DS_FRAME in *;lia.
   + change (sp<=ac_sp F-32);unfold sp,SAU_DS_FRAME in *;lia.
   + pose proof (proj1 ctx);unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia.
   + change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.CSTR_STACK_SA<=sp).
     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.CSTR_STACK_SA,ARM_STACK_A. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A with 4160.
     unfold sp,SAU_DS_FRAME in *;lia.
 - intros [val dx] sx Rx ms (grow & ret).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.cstrSA_post in ret;cbv beta iota zeta in ret.
   destruct ret as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & fx & fcx &
      mx & cx & lx & -> & frm & next & frame' & pres & good & tick & h & t & b & vm & keep & result).
   assert (out:exists extra ptr,b0=wz ptr /\ lx=extra++blocks /\
     d_arena dx=DriverAstrDefHeaderHeldAU.allocated extra++d_arena d /\ returned val extra ptr mx).
   { destruct val as [bytes|].
     - destruct result as (p & a & alloc & reg & arena & cells & chars & nul & size).
       exists [(p,a,16+zlength bytes)],(a+16). split;[exact reg|]. split;[exact alloc|]. split;[exact arena|].
       exists p,a. split;[reflexivity|]. split;[reflexivity|]. split;[|exact (conj cells (conj chars (conj nul size)))].
       pose proof next as (_ & _ & _ & _ & _ & heap & _). rewrite alloc in heap.
       pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.bounds G Rx sx [(p,a,16+zlength bytes)] blocks lb mx (p,a,16+zlength bytes) heap (or_introl eq_refl)) as [low upper].
       change (0<=a) in low. change (a+(16+zlength bytes)<=ATOP) in upper. pose proof (@ATOP_hi rc);unfold ATOP_MAX in *;lia.
     - destruct result as (reg & alloc & arena). exists [],0. exact (conj reg (conj alloc (conj arena (conj eq_refl eq_refl)))). }
   destruct out as (extra & ptr & -> & -> & arena & value).
   exists extra,ptr,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,fx,fcx,mx,cx.
   split;[reflexivity|]. split;[exact frm|]. split;[exact grow|]. split.
   + eapply (K.recover F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx dx sx Rx cx extra lo mid);
       eassumption.
   + split;[exact value|]. split;[exact (K.slots F FB sv m mx lo mid len frame frame')|].
     exact (K.block_cells F FB key hb pre la lb m mx keep).
Qed.
End String.
