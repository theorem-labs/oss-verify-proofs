(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TrInitApi6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/TrInit6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation dsR_vals6a := (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition dvals6a := Tree.Result.initial_values AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc.

Definition BRi6a := Tree.Result.initial s6a_segs AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc.

Definition TI_CLOB6a : list reg := [10; 11; 12; 13; 14; 15; 16; 17]%bv.
Definition TI_FRAME6a : Z := 16.
 
Definition IB_FRAME6a : Z := 16 + Callee6a.AM_STK.
Definition A6A_TR_INIT : Z := AddrAUS.f__tr_init.
Definition A6A_INIT_BLOCK : Z := AddrAUS.f_init_block.

End FXG.
