(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA RtCellsA FrameOccA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamStringAU StreamStringModelAU StreamMessageAU StreamViewAU StreamFieldAU StreamSourceAU StreamFoldAU SerializerScalarsAU SerializerStateAU SerializerGeometryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module Sc:=SerializerScalarsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamLocalsAU StreamHeaderAU.
Module Loc:=StreamLocalsAU.
Section Word.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface)(F:actxA)(R:footprint)(st:AsanCtrl.astate)(LB:list ABase.ablock)(f:Z)(start:mem)(hdr:word)(sav:list cell).
Let SPF:=ac_sp F. Let sp:=SPF + -160. Let q:=shadow_of f. Let W:=ARM_STACK_A-160.
Let S:=SPF+SAU_S_OFF. Let L:=ac_L F. Let lo:=ac_lo F. Let BL:=fb f::LB.
Let frame:=St.frame AI L st LB R SPF f S lo W start hdr sav.
Hypothesis HSM:FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Hypothesis FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Hypothesis FLAG:FrameFlagA.fake_flag_a AI.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W.
Variables (FR:bvmap 5 word)(fc:bv 32)(gp s7 s8 s10:word)(pv:Z).
Let cpu:=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv.
Lemma put df p b n acc m ret v saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 frame acc m -> Loc.live df f m p b n -> ret mod 2=0 ->
 evtF psegsAUS R (StreamFoldAU.at_pc FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv
   (fun u m' => frame u m' /\ Loc.live df f m' p b n) ret saved (acc++DslState.ser_u32 v))
 (cpu (wz AddrAUS.f_dsl_ser_u32) (wz ret) t0 t1 t2 (wz S) (wz v) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros FR0 LC EVEN. eapply StreamHeaderAU.word_step;first [exact FR0|exact NS|exact AL|exact GE|exact HSM|exact FREL|exact FLAG|exact EVEN|solve [split;eassumption]|idtac].
 intros u mm mm' Fu Lu MU FK;eapply Loc.through_call;eassumption.
Qed.
End Word.
