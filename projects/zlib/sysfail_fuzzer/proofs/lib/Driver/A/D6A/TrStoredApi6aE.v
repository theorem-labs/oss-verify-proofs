(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TrStoredApi6aE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/TrApi6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition SB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition SB_FRAME6a : Z := 32.
Definition A6A_TR_STORED_BLOCK : Z := AddrAS.f__tr_stored_block.

Definition tsb_src6a (F : franges) (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state)
           (buf : option Z) (bufp stored_len : Z) : Prop :=
  stored_len <> 0 ->
  exists off, buf = Some off /\ bufp = p_window p + off /\ 0 <= off
    /\ off + stored_len <= arr_len (ds_window ds)
    /\ cells s6a_segs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds))
    /\ (forall j, off <= j < off + stored_len -> 0 <= arr_get (ds_window ds) j < 256)
    /\ 0 <= p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63
    /\ disj_franges F (p_window p) (arr_len (ds_window ds))
    /\ shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds)) /\ rwin mem (p_window p) (arr_len (ds_window ds)).

Definition tr_stored_block_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word)
         (sp : Z) (buf : option Z) (bufp stored_len last : Z),
    asan_memcpy_run6aFk ->

    BRH F S p PBL -> sub_franges F (S + 5944) 4 -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_stored_block ds buf stored_len last) <= PBL ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp (SB_FRAME6a + AM_STK) ->
    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    tsb_src6a F mem p ds buf bufp stored_len -> UBT S p ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> rwin mem (p_pending_buf p) PBL ->
    stk_shz0 s6a_segs mem (sp - SB_FRAME6a) AM_STK ->
    HIGHMEM_LO <= sp - SB_FRAME6a - AM_STK -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw stored_len ->
    getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG (sp - SB_FRAME6a - AM_STK) (SB_FRAME6a + AM_STK) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> win_shad_rng RNG (p_pending_buf p) PBL ->
    (stored_len <> 0 -> rng RNG bufp stored_len /\ win_shad_rng RNG bufp stored_len) ->
    Tree.Result.post
      (fun R m' => mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_STORED_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom))
      (BR6a F mem0 S p PBL) (tr_stored_block ds buf stored_len last)
      (Tree.Result.stack (Some (fun m' => stk_shz0 s6a_segs m' (sp - SB_FRAME6a) AM_STK)) regs SB_CLOB6a).

End FXG.
