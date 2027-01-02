(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Open Scope Z_scope.
Lemma raw_model hp (d:DS) c pay cfg (s:PStateA) :
 vm_rel hp pay cfg d c -> vm_wf d ->
 DslPrimD.dsl_u8 d s=mret (U_u8.u8_val c (to_bytes (d_prog d)),sd_pc d (U_u8.u8_pc c)) s.
Proof.
 intros REL WF. rewrite SA_A50_lib.dsl_u8_runA.
 apply (f_equal (fun p=>mret p s)). apply injective_projections.
 - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp pay cfg d c REL WF)).
 - pose proof REL as (_ & _ & PC & _ & FE & _). exact (SA_A29_proof.choice_state29A d c PC FE).
Qed.

Lemma choice_model hp n (d:DS) c pay cfg (s:PStateA) :
 vm_rel hp pay cfg d c -> vm_wf d -> (n<>0)%N ->
 DslPrimD.dsl_choice n d s=mret (((Z.to_N (U_u8.u8_val c (to_bytes (d_prog d))) mod n)%N),sd_pc d (U_u8.u8_pc c)) s.
Proof.
 intros REL WF NZ. rewrite SA_A50_lib.dsl_choice_runA, SA_A50_lib.choiceDA_u8 by exact NZ.
 pose proof REL as (_ & _ & PC & _ & FE & _).
 rewrite (SA_A29_proof.choice_state29A d c PC FE), (proj1 (A_hsiteSA.u8_simA hp pay cfg d c REL WF)).
 reflexivity.
Qed.
