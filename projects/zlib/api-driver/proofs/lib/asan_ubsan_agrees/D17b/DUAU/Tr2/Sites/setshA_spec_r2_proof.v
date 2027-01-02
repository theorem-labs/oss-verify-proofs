(*                         the PROOF of AU site setshA_spec_r2 (                                 , md5         ; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2_proof), by              the instance of the AU kit
   lemma Sp/ASpKitX.setshA_spec (port of 11-15 Both/DUA/Sp/ASpKitX.v l.70) at e = __asan_set_shadow_f8, v = 0xf8, with the
   callee walk D6A/AsanSetShF6a.set_shadow_f8_run6aF (port of 11-15 Both/D6A/AsanSetShF6a.v l.108), exactly as 11-15
   A_tr_X.v l.107 uses it. No Section hypotheses.
   EDITION 2 (                 , with the site's edition 2): APPENDED setshA_00_r2_proof : setshA_00_r2_stmt, the same kit
   lemma at D6A/AsanSetShF6a.set_shadow_00_run6aF (11-15 AsanSetShF6a.v l.82); setshA_spec_r2_proof unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a CalleeSF6a AsanSetShF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import setshA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.   (* LAST *)
Open Scope Z_scope.

Section Proof.
  Context {rc : runConstT}.

  Theorem setshA_spec_r2_proof : setshA_f8_r2_stmt.
  Proof.
    unfold setshA_f8_r2_stmt.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n
      D0 N0 DN MP RTM MI EA0 EA1 R1 R2.
    exact (ASpKitX.setshA_spec _ _ AsanSetShF6a.set_shadow_f8_run6aF
             RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n
             D0 N0 DN MP RTM MI EA0 EA1 R1 R2).
  Qed.

  (** EDITION 2: the __asan_set_shadow_00 instance *)
  Theorem setshA_00_r2_proof : setshA_00_r2_stmt.
  Proof.
    unfold setshA_00_r2_stmt.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n
      D0 N0 DN MP RTM MI EA0 EA1 R1 R2.
    exact (ASpKitX.setshA_spec _ _ AsanSetShF6a.set_shadow_00_run6aF
             RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n
             D0 N0 DN MP RTM MI EA0 EA1 R1 R2).
  Qed.
End Proof.
