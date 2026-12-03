(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_dkitF.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Walk.
Context {rc : runConstT}.

Lemma crc0_runA_ok : crc0_runA.
Proof.
  unfold crc0_runA.
  intros RNG F fc sp lo Q m x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LO SP16 SPH SPL ST MI RT RIMG RSTK K.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
   
  zstep. zstep. zstep.
   
  zstep. carve_frame 144%nat ST. do 7 zstep. do 6 zstep.
  zstep. brF_t K0. clear K0.
   
  do 16 zstep. release_frame FR ST sp.
   
  zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  try (match goal with |- context [Z_to_bv 64 (?a + 144)] => replace (a + 144) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST].
Qed.

Lemma adler0_runA_ok : adler0_runA.
Proof.
  unfold adler0_runA.
  intros RNG F fc sp lo Q m x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LO SP16 SPH SPL ST MI RT RIMG RSTK K.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
   
  zstep. zstep. zstep.
   
  zstep. carve_frame 176%nat ST. do 7 zstep. do 6 zstep.
   
  do 9 zstep. brF_t K0. clear K0.
   
  zstep. brF_t K1. clear K1.
   
  do 14 zstep. release_frame FR ST sp.
   
  zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  try (match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST].
Qed.

End Walk.
