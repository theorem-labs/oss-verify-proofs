(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt A_irwStmt A_pureA ZiPureStmtA ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU StreamContextAU StreamViewAU StreamLocalsAU DescriptorLocalsAU SerializerStateAU SerializerGeometryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslBytes DslState DState DslZlib DslZlibS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module C:=StreamContextAU.
Module A:=StreamAccessAU.
Module Loc:=StreamLocalsAU.
Local Notation LIB:=LibRepFullA.librepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamObjectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamOutputAU StreamLeafAU SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPendingA2 ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamScalarAU StreamDeflateCodeAU StreamInflateCodeAU StreamPendingAU StreamFieldAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamQueryWords.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
Module D:=StreamDeflateCodeAU.
Module I:=StreamInflateCodeAU.
Section Prefix.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)
 (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list (AsanCtrl.aptr*Z*Z)) (errv:word)(f:Z) (m0 md:mem)(hdr:word)(sav:list cell)(FR:bvmap 5 word)(gp:word).
Let LB:=A_minvA.LBa F LA LBL. Let BL:=fb f::LB. Let SPF:=ac_sp F. Let sp:=SPF + -160. Let q:=shadow_of f.
Let S:=SPF+SAU_S_OFF. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let whole:=A_vnvA.vnv_entW (ac_L F) lo SPF ++[(S,S+20)].
Let frame:=St.frame AI (ac_L F) (psa_m st) LB R SPF f S lo W md hdr sav.
Hypothesis HSM:FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Hypothesis FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Hypothesis FLAG:FrameFlagA.fake_flag_a AI.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R.
Hypothesis MO:A_minvA.MemInvAo LIB LibRepA.hpA AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB whole m0 md. Hypothesis WM0:wmono psegsAUS m0 md.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect (ac_L F) LB SPF f S lo.
Hypothesis RP:rng R f 512. Hypothesis RQ:rng R q 64. Hypothesis STORE:SerializerSetupAU.storage md SPF f d.
Variables (slot:N)(z:zstrm)(hn:Z). Hypothesis HI:(slot<16)%N.
Let pv:=nthN slot (pws c) 0.
Definition machine fc s7 s8 s10:=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv.
Local Notation pc ofs := (addr! (AddrAUS.f_dsl_serialize+ofs)).
Definition entry (df:bool) s8 s10 acc ms :=
 let len:=if df then 160 else 176 in
 exists fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sd m p b,
 ms=machine fc (wz(f+len)) s8 s10 (wz(if df then AddrAUS.f_deflateGetDictionary else AddrAUS.f_inflateGetDictionary))
   (wz (if df then pc 0x52c else pc 0x324)) t0 t1 t2 (wz pv) (wz AddrAUS.d_ser_win) (wz(f+len)) a3 a4 a5 a6 a7 sd t3 t4 t5 t6 m /\ frm0 fc /\ frame acc m /\ Loc.live df f m p b 0.
Local Ltac raw proof := eapply evtF_cut;[eapply proof|];intros ? ->.
Local Ltac data proof := eapply evtF_cut;[eapply proof;first [eassumption|unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in GE;lia]|];intros ? ->.
Local Tactic Notation "put" constr(kind) constr(fc0) hyp(frame0) hyp(loc0) ident(frame1) ident(loc1) :=
 eapply evtF_cut;[eapply (StreamScalarAU.put AI F R (psa_m st) LB f md hdr sav HSM FREL FLAG NS AL GE FR fc0) with (df:=kind);
   [exact frame0|exact loc0|reflexivity]|];
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & frame1 & loc1).
Variables (fc:bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6:word).
Hypothesis FC:frm0 fc.
Lemma inflate s8 s10 ist acc m : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some(ZO_inf z ist);h_n:=hn|} ->
 frame acc m -> Loc.live false f m 0 0 0 ->
 evtF psegsAUS R (entry false s8 s10 (acc++DslState.ser_i64(InflateApi2.inflateMark_m ist)))
 (machine fc (wz(f+176)) s8 s10 (wz(pc 0x2ec)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6 m).
Proof.
 intros NTH F0 L0. raw I.query.
 eapply evtF_cut;[eapply(StreamLeafAU.mark AI F K SPE R d st c LA LBL errv f m0 md hdr sav) with (slot:=slot)(z:=z)(hn:=hn)(ist:=ist)(acc:=acc);
     first [exact NTH|exact F0|exact L0|eassumption|reflexivity]|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m1 & -> & FC' & MS & F1 & L1).
 rewrite ret_pc_even by (vm_compute;easy). raw I.low_word.
 put false fc' F1 L1 F2 L2. raw I.high_word. put false fc' F2 L2 F3 L3. raw I.dictionary.
 apply evtF_done;unfold entry;do 17 eexists;split;[reflexivity|];split;[exact FC'|];split.
 - rewrite <-StreamQueryWords.long_words by exact MS;rewrite app_assoc;exact F3.
 - exact L3.
Qed.
Lemma deflate ds acc m : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 frame acc m -> Loc.live true f m 0 0 0 ->
 evtF psegsAUS R (entry true (wz(f+144)) (wz(f+128)) (acc++ZSerPub.ser_pending(DeflateApi2.deflatePending14_m ds)++DslState.ser_u64(A_dbStmt.dboundA (d_t d) ds 0)))
 (machine fc (wz(f+160)) (wz(f+144)) (wz(f+128)) (wz(pc 0x49c)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6 m).
Proof.
 intros NTH F0 L0. raw D.query.
 pose proof (StreamPendingAU.pending AI F K SPE R d st c LA LBL errv f m0 md hdr sav FR fc (wz(pc 0x4ac)) gp t0 t1 t2 (wz SPF) (wz sp) a3 a4 a5 a6 a7 (wz q) (wz f) (wz S) (wz pv) sd (wz(f+160)) (wz(f+144)) (wz f) (wz(f+128)) (wz SHB) t3 t4 t5 t6 CTX FP MO KP0 WM0 NS AL GE PROT ltac:(reflexivity) FC slot z hn HI RP RQ STORE ds acc m NTH F0 L0) as PC.
 destruct (DeflateApi2.deflatePending14_m ds) as [[v p] b] eqn:EQ. eapply evtF_cut;[exact PC|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m1 & -> & FC' & VR & PR & BR & F1 & L1).
 rewrite ret_pc_even by (vm_compute;easy). raw D.pending_status.
 put true fc' F1 L1 F2 LC2. raw D.pending_high. put true fc' F2 LC2 F3 LC3.
 pose proof (proj1(proj1(proj2 LC3))) as PD. data D.pending_value. put true fc' F3 LC3 F4 LC4.
 pose proof (proj1(proj2(proj2 LC4))) as BD. data D.bits_value. put true fc' F4 LC4 F5 LC5.
 raw D.bits_high. put true fc' F5 LC5 F6 LC6. raw D.bound.
 eapply evtF_cut;[eapply (StreamLeafAU.bound AI F K SPE R d st c LA LBL errv f m0 md hdr sav) with (slot:=slot)(z:=z)(hn:=hn)(ds:=ds);
    first [exact NTH|exact F6|exact LC6|eassumption|reflexivity]|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m2 & -> & FC2 & BOUND & FB & LB2).
 rewrite ret_pc_even by (vm_compute;easy). raw D.low_word. put true fc2 FB LB2 F8 LC8.
 raw D.high_word. put true fc2 F8 LC8 F9 LC9. raw D.dictionary.
 apply evtF_done;unfold entry;do 17 eexists;split;[reflexivity|];split;[exact FC2|];split.
 - cbn [ZSerPub.ser_pending]. rewrite <- StreamQueryWords.int_words by exact VR.
   rewrite <- U_serkitSU.i64_wordsSU by exact BR. rewrite <- U_serkitSU.u64_wordsSU by exact BOUND.
   rewrite U_serkitSU.lw_loSU in F9;rewrite !app_assoc;exact F9.
 - exact LC9.
Qed.
End Prefix.
