(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation hp := LibRepA.hpA.
Module A50 := SA_A50_lib.
Module AM := A_hsiteSA.
Module U8 := U_u8.
Lemma byte_model n (d:DS) c PAY CFG (s:PStateA) :
 vm_rel hp PAY CFG d c -> vm_wf d -> (n<>0)%N ->
 DslPrimD.dsl_choice n d s=mret (((Z.to_N (U8.u8_val c (to_bytes (d_prog d))) mod n)%N),sd_pc d (U8.u8_pc c)) s.
Proof.
 intros RL WF NZ. rewrite A50.dsl_choice_runA, A50.choiceDA_u8 by exact NZ.
 pose proof RL as (_ & _ & PC & _ & FE & _).
 rewrite (SA_A29_proof.choice_state29A _ _ PC FE).
 destruct (AM.u8_simA hp PAY CFG d c RL WF) as (E & _). rewrite E. reflexivity.
Qed.
Lemma short_model (d:DS) c PAY CFG (s:PStateA) :
 vm_rel hp PAY CFG d c -> vm_wf d ->
 DslPrimD.dsl_u16 d s= mret (H_u16.u16_val c (to_bytes (d_prog d)),sd_pc d (H_u16.u16_pc c (to_bytes (d_prog d)))) s.
Proof.
 intros RL WF. rewrite A50.dsl_u16_runA. f_equal. apply injective_projections.
 - exact (proj1 (A50.u16_simA hp PAY CFG d c RL WF)).
 - cbn [snd]. rewrite A50.u16DA_snd.
   pose proof RL as (_ & _ & PC & _ & FE & _).
   rewrite (SA_A29_proof.choice_state29A _ _ PC FE).
   set (c1:=set_pc c (U8.u8_pc c)). set (d1:=sd_pc d (U8.u8_pc c)).
   assert (PC1:mv_pc c1=d_pc d1) by reflexivity.
   assert (FE1:mv_frame_end c1=d_fe d1) by exact FE.
   rewrite (SA_A29_proof.choice_state29A d1 c1 PC1 FE1).
   pose proof (f_equal mv_pc (proj2 (A_take.u16_two_u8A c (to_bytes (d_prog d))))) as E.
   change (H_u16.u16_pc c (to_bytes (d_prog d))=U8.u8_pc c1) in E. rewrite E.
   destruct d;reflexivity.
Qed.
