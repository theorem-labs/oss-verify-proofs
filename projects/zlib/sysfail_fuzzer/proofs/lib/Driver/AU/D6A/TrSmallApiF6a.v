(* SPDX-License-Identifier: MIT *)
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Definition tr_flush_bits_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    BRH F S p PBL -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_flush_bits ds) <= PBL -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp FB_FRAME6a -> HIGHMEM_LO + FB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - FB_FRAME6a) FB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    Tree.Result.post
      (fun R m' => mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_FLUSH_BITS) mem s6a_rom) (mkst R ra m' s6a_rom))
      (BR6a F mem0 S p PBL) (tr_flush_bits ds)
      (Tree.Result.stack None regs FB_CLOB6a).

End FXG.
