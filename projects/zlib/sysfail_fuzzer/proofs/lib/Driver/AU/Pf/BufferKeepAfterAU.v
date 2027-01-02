(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import BufferKeepWalkAU.
Definition source (file:bool) p := if file then AddrAUS.d_sc_file else p.
Section Return.
 Context {rc:runConstT}.
 Variable file:bool. Variables (R:footprint) (m:word->option byte) (sp lo v kind p len:Z).
 Variables (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
 Variables (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop).
 Local Notation stack:=(sp + -48).
 Let regs ret stk r0 r1 b0 b1 b2 b3 p2 p3 p4 :=
   mkR ret stk gp tp t0 t1 t2 r0 r1 b0 b1 b2 b3 a4 a5 a6 a7 p2 p3 p4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
 Let at_pc rs pc := evtF psegsAUS R Q (MS rs fr (wz pc) fc None m (seg_rom psegsAUS)).
 Lemma refused : lo+48<=sp -> sp<=2^64 -> rng R lo (sp-lo) -> stk psegsAUS m lo stack -> save file m sp ra s0 s1 s2 s3 s4 -> mem_inv psegsAUS m ->
   (stk psegsAUS m lo sp -> Q (MS (regs ra (wz sp) s0 s1 (wz 0) a1 a2 a3 s2 s3 s4) fr (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
   at_pc (regs (wz (allocated file)) (wz stack) (wz len) (wz kind) (wz 0) a1 a2 a3 (wz v) (saved3 file p s3) s4) (allocated file).
 Proof.
  intros LO HI FP ST (head & H & FR) MI K. pose proof ST as (L & _).
  pose proof FR as ((_ & LF & HF & _) & _). cbn [cells_size csize Nat.add] in HF.
  destruct file;unfold regs,at_pc,allocated,entry,saved3 in *;cbn in H;[destruct H as (bs & ->)|subst head].
  - zstep. brF_t T. clear T. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done. exact (K ST).
  - zstep. brF_t T. clear T. do 7 zstep. release_frame FR ST sp. zstep. apply evtF_done. exact (K ST).
 Qed.
 Lemma copy q : 0<q<2^64 ->
   at_pc (regs (wz (copied file)) (wz stack) (wz len) (wz kind) (wz q) (wz (source file p)) (wz len) a3
          (wz v) (dst3 file p q) (dst4 file q s4)) AddrAUS.f___asan_memcpy ->
   at_pc (regs (wz (allocated file)) (wz stack) (wz len) (wz kind) (wz q) a1 a2 a3 (wz v) (saved3 file p s3) s4) (allocated file).
 Proof.
  intros QR K. destruct file;unfold regs,at_pc,allocated,copied,entry,source,dst3,dst4,saved3 in *;cbn iota in *.
  - zstep. brF_f T. clear T. do 6 zstep. exact K.
  - zstep. brF_f T. clear T. do 4 zstep. exact K.
 Qed.
 Lemma put q : lo+48<=sp -> sp<=2^64 -> rng R lo (sp-lo) -> stk psegsAUS m lo stack -> save file m sp ra s0 s1 s2 s3 s4 -> mem_inv psegsAUS m ->
   (stk psegsAUS m lo sp -> at_pc (regs ra (wz sp) s0 s1 (wz v) (wz kind) (wz q) (wz len) s2 s3 s4) AddrAUS.f_dsl_hput) ->
   at_pc (regs (wz (copied file)) (wz stack) (wz len) (wz kind) a0 a1 a2 a3 (wz v) (dst3 file p q) (dst4 file q s4)) (copied file).
 Proof.
  intros LO HI FP ST (head & H & FR) MI K. pose proof ST as (L & _).
  pose proof FR as ((_ & LF & HF & _) & _). cbn [cells_size csize Nat.add] in HF.
  destruct file;unfold regs,at_pc,copied,entry,dst3,dst4 in *;cbn in H;[destruct H as (bs & ->)|subst head].
  - do 10 zstep. release_frame FR ST sp. zstep. exact (K ST).
  - do 11 zstep. release_frame FR ST sp. zstep. exact (K ST).
 Qed.
End Return.
