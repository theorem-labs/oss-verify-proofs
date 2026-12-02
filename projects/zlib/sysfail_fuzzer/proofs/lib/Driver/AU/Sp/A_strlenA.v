(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeI6a RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section I23A.
  Context {rc : runConstT}.

  Definition strlen_okA (RNG : footprint) (m : mem) (sp s : Z) (str slack : list byte) : Prop :=
    rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (Z_to_bv 64 s) (length str + S (length slack))
      = Some (str ++ Z_to_bv 8 0 :: slack)
    /\ ~ In (Z_to_bv 8 0) str
    /\ (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ 0 <= s /\ s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) < 2 ^ 64
    /\ shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m
    /\ mem_inv psegsAUS m
    /\ HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK /\ sp <= 2 ^ 47
    /\ stk_shz0 psegsAUS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
    /\ (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
        \/ sp <= s)
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ rng RNG (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
    /\ rng RNG s (Z.of_nat (length str) + 1 + Z.of_nat (length slack))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG s (Z.of_nat (length str) + 1).

  Definition strlen_keptA (m m' : mem) (sp : Z) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) m m'
    /\ stk_shz0 psegsAUS m' sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
    /\ (forall x, m x <> None -> m' x <> None) /\ mem_inv psegsAUS m'.
End I23A.
