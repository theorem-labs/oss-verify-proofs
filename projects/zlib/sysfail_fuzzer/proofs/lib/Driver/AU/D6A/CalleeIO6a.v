(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_read.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Abbreviation A6A_READ_TR := AddrAUS.f___interceptor_trampoline_read%Z.

 
Definition rt_io_slots (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m AddrAUS.d__ZN14__interception9real_readE
    [Cells.C8 (Z_to_bv 64 AddrAUS.f_read)]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m AddrAUS.d__ZN6__asanL11asan_initedE
       [Cells.C1 (Z_to_bv 8 1); Cells.C1 (Z_to_bv 8 1)].

Section CANSEC1. Context {rc : runConstT}.



Definition read6a_post (RNG : ExecF.footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z)
    (m : word -> option byte) (a : read_ans) (RNG' : ExecF.footprint) : machine_state -> Prop :=
  fun ms' => I_read.read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B n junk errv lo m a RNG' ms'
             /\ stk_shz0 s6a_segs (ms_mem ms') (bv_unsigned sp) AM_STK.



Definition read_run6a : Prop :=
  forall (RNG : ExecF.footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fd B count : Z) (junk : list byte) (errv : word),
    rt_cellsA m -> rt_io_slots m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs m ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs m (bv_unsigned sp) AM_STK -> MemRel.mapped m (bv_unsigned sp - AM_STK) AM_STK ->
    a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 B -> a2 = Z_to_bv 64 count ->
    3 <= fd < 2 ^ 32 -> 1 <= count <= 16777216 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m B [Cells.CB (Z.to_nat count) junk] ->
    AddrAUS.img_hi <= B -> B + count <= bv_unsigned sp - AM_STK ->
    shz s6a_segs m B count -> asan_win m B count ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m (bv_unsigned tp - 164) [Cells.C4 errv] ->
    AddrAUS.d__ZN11__sanitizerL26internal_alloc_placeholderE <= bv_unsigned tp - 164 -> bv_unsigned tp - 160 <= AddrAUS.img_hi ->
    ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    ExecF.rng RNG (bv_unsigned tp - 164) 4 -> ExecF.rng RNG B count ->
     
    ExecF.rng RNG (AsanEmbed.shad (64 * (B / 64)))
                  (AsanEmbed.shad (64 * ((B + count + 63) / 64)) - AsanEmbed.shad (64 * (B / 64))) ->
    implA asegs RNG (enode (NRead fd B count) (dec_read B count))
      (ITreeAU2.epostF (read6a_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B (Z.to_nat count) junk errv
                          (bv_unsigned sp - AM_STK) m))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_READ_TR) fc None m (seg_rom asegs)).

End CANSEC1.
