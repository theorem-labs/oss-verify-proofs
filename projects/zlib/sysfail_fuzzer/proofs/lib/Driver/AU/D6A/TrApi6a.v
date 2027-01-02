(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TrApi6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/TrApi6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Record UBT (S : Z) (p : ds_ptrs) : Prop := UBT_ {
  ubt_S8 : S mod 8 = 0;
  ubt_S1 : 0 < S;
  ubt_pb1 : 0 < p_pending_buf p;
  ubt_win1 : 0 < p_window p;
  ubt_strm1 : 0 < p_strm p;
  ubt_strm8 : p_strm p mod 8 = 0 }.

End FXG.
Ltac open_ubt H :=
  pose proof (ubt_S8 _ _ H) as US8; pose proof (ubt_S1 _ _ H) as US1;
  pose proof (ubt_pb1 _ _ H) as UPB1; pose proof (ubt_win1 _ _ H) as UWIN1;
  pose proof (ubt_strm1 _ _ H) as USTRM1; pose proof (ubt_strm8 _ _ H) as USTRM8.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
Definition FB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30]%bv.
Definition FB_FRAME6a : Z := 16.
Definition A6A_TR_FLUSH_BITS : Z := AddrAUS.f__tr_flush_bits.

Definition tr_flush_bits_run6a : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    BRH F S p PBL -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_flush_bits ds) <= PBL -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp FB_FRAME6a -> HIGHMEM_LO + FB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    Tree.Result.post
      (fun R m' => msteps s6a_segs (mkst regs (zw A6A_TR_FLUSH_BITS) mem s6a_rom) (mkst R ra m' s6a_rom))
      (BR6a F mem0 S p PBL) (tr_flush_bits ds)
      (Tree.Result.stack None regs FB_CLOB6a).

End FXG.
