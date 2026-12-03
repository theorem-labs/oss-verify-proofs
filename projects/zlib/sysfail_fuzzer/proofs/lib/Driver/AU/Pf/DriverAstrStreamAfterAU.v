(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SerializerStateAU SerializerGeometryAU.
#[local] Abbreviation LIB := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation Slot F := (ac_sp F+SAU_S_OFF).
#[local] Abbreviation LB F LA LBL := (A_minvA.LBa F LA LBL).
#[local] Abbreviation WW F := (SerializerGeometryAU.writes (ac_L F) (ac_sp F) (Slot F) (ac_lo F)).
#[local] Abbreviation WO F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)++[(Slot F,Slot F+20)]).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamContextAU.
#[local] Abbreviation WD F := ((AddrAUS.d_ser_win,AddrAUS.d_ser_win+32768)::WO F).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamWindowAU StreamWindowStateAU StreamRebaseAU StreamDictionaryAU StreamFieldAU StreamLocalsAU StreamFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Module Ge:=SerializerGeometryAU. Module St:=SerializerStateAU. Module Loc:=StreamLocalsAU.
Section After.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)(d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list(AsanCtrl.aptr*Z*Z))(errv:word)(f:Z)(m0 me md:mem)(hdr:word)
 (x1 gp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:word).
Let sav:=A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Let LB0:=LB F LA LBL. Let BL:=fb f::LB0. Let SPF:=ac_sp F. Let sp:=SPF + -160. Let q:=shadow_of f.
Let S:=Slot F. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let frame from:=St.frame AI (ac_L F) (psa_m st) LB0 R SPF f S lo W from hdr sav.
Let post u:=SAU_ser_callS.ser_postSAU (DriverAstrSerializationFrameAU.with_string LIB) HP AI F R m0 u d st x1 (wz SPF) gp (wz RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Hypothesis buffer : KeepDefsSAU.astr_okSAU m0.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R. Hypothesis MO:A_minvA.MemInvAo LIB HP AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB0 (WO F) m0 md. Hypothesis WM0:wmono psegsAUS m0 md.
Hypothesis Z0:stk_shz0 psegsAUS me SPF ARM_STACK_A. Hypothesis ME:munch (WW F) me md.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect (ac_L F) LB0 SPF f S lo.
Hypothesis RP:rng R f 512. Hypothesis RQ:rng R q 64. Hypothesis MAP:MemRel.mapped md q 64.
Variables (FR:bvmap 5 word)(fc:bv 32)(pv:Z)(s8 s10 sv:word)(df:bool).
Let k:=if df then 20 else 22. Let N:=if df then 4128 else 4176.
Let s7:=wz(f+Loc.len_slot df).
Let cpu:=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv.
Lemma finish acc m mt v bs p b ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 frame md acc m -> Loc.live df f m p b 0 -> frm0 fc -> StreamDictionaryAU.result F f (Loc.len_slot df) N acc m mt v bs ->
 evtF psegsAUS R (post (acc++DslZlib.ser_window(v,bs))) (cpu (wz(AddrAUS.f_dsl_serialize+StreamWindowAU.return_ofs df)) ra t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 sv t3 t4 t5 t6 mt).
Proof.
 intros FM LC FC (VB & BND & FB & LNG & BY & BUF & MU & WM & MI).
 assert (EQ:Loc.len_slot df=8*k) by (destruct df;reflexivity).
 assert (K0:8<=k<=62) by (destruct df;cbv;easy). assert (SZ:0<N<=8352) by (destruct df;cbv;easy).
 pose proof MU as MD;rewrite EQ in MD. destruct (StreamRebaseAU.rebase F K SPE R st LA LBL f m0 me md hdr sav CTX KP0 WM0 Z0 ME NS AL GE PROT k N K0 SZ m mt acc FM MD WM MI)
  as (FMT & KEEP & MONO & SHADOW).
 assert (LC':Loc.live df f mt p b (if v=?0 then Prelim.zlength bs else 0)).
 { eapply (StreamWindowStateAU.returned SPF f S lo W GE df p b _ m mt N);[exact SZ|exact LC|exact MU|exact WM|]. unfold ZIface.Z_OK in LNG;destruct (v=?0);exact LNG. }
 assert (MP:MemRel.mapped mt q 64).
 { pose proof (St.mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FM) as W1. pose proof(wmono_trans _ _ _ _ W1 WM) as WMT.
   intros x X. specialize (MAP x X). pose proof(WMT x) as WX. rewrite !ref_wview_overlay in WX;[exact(WX MAP)| |].
   all:pose proof GE as G;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in G;unfold q in *;unfold SHB in *;lia. }
 eapply evtF_cut.
 { eapply StreamWindowAU.emit with (d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(F:=F)(K:=K)(SPE:=SPE)(m0:=m0)(hdr:=hdr)(sav:=sav)(df:=df)(p:=p)(b:=b);
   first [exact FMT|exact LC'|exact KEEP|exact MONO|exact VB|exact BND|exact BY|eassumption|solve [CoreCallsAU.note_laws]]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mr & -> & FF & LF).
 eapply evtF_cut.
 { eapply StreamWindowAU.release with (start:=mt)(st:=st)(LA:=LA)(LBL:=LBL)(F:=F)(p:=p)(b:=b)(v:=v)(bs:=bs);first [exact FF|exact LF|eassumption]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mret & -> & FIN).
 eapply DriverAstrStreamFinishAU.release with (hdr:=hdr)(LA:=LA)(LBL:=LBL)(errv:=errv)(c:=c)(K:=K)(SPE:=SPE);first [exact FIN|exact KEEP|exact MONO|exact SHADOW|exact MP|eassumption].
Qed.
End After.
