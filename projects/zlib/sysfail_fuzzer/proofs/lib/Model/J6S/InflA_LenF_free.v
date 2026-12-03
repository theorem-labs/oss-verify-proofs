(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_LenF_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_LenF.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarbBase InflateInvTab.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateGarbFast InflateInv InflateInvKit InflateInvRun InflateInvFastC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout IS6 InflMem InflArmLib6_free InffastModel InffastCtx InffastSafe IfSpec IfShape.
Import ListNotations.
Local Open Scope Z_scope.
 

 

#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition gfast_ob_stmt : Prop := forall s c ob r, arr_len ob = arr_len (ic_outbuf c) ->
  (forall i, 0 <= i < ic_next_out c -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  ffG (mkW s (icset_outbuf c ob) r) = ffG (mkW s c r).
Definition fframe_stmt : Prop := forall s c r,
  let w1 := inflate_fast (mkW s c r) in
  ic_next_out c <= ic_next_out (w_c w1)
  /\ arr_len (ic_outbuf (w_c w1)) = arr_len (ic_outbuf c)
  /\ (forall i, (i < ic_next_out c \/ ic_next_out (w_c w1) <= i) -> arr_get (ic_outbuf (w_c w1)) i = arr_get (ic_outbuf c) i).
End FXG.
