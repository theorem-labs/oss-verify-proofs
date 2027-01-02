(*                         the PROOF of AU site memsetA_spec_r2 (                                   by            , md5
   3442b88d; module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2_proof), by              the AU kit
   lemma Sp/ASpCallee.memsetA_spec (port of 11-15 Both/DUA/Sp/ASpCallee.v l.44) with its Section hypothesis MSETR discharged by
   D6A/AsanCalleeR6a.asan_memset_run6aR_ok (port of 11-15 Both/D6A/AsanCalleeR6a.v l.45; __asan_memset BYTECMP equal 144/144).
   No Section hypotheses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpCallee.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import memsetA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.   (* LAST *)
Open Scope Z_scope.

Section Proof.
  Context {rc : runConstT}.

  Theorem memsetA_spec_r2_proof : memsetA_spec_r2_stmt.
  Proof.
    unfold memsetA_spec_r2_stmt. intros.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpCallee.memsetA_spec
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok); eassumption.
  Qed.
End Proof.
