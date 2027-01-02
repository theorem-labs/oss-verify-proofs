(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require Import CloseModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClosePathAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_walk.
Section Branch.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (H:Z).
  Variables (ra sp gp tp t0 t1 t2 s0 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
  Let regs r pc x21 x22 x23 x24 x25 a0 a1 a2 a3 a4 a5 a6 a7 :=
   evtF psegsAUS R Q (MS (mkR r sp gp tp t0 t1 t2 s0 (wz H) a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 x21 x22 x23 x24 x25 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS)).
  Lemma prepare pv x21 s6 a1 a2 a3 a4 a5 a6 a7 :
   regs (wz 0x8cfdc) AddrAUS.f_dsl_u8 x21 (wz pv) s7 s8 s9 s11 a1 a2 a3 a4 a5 a6 a7 ->
   regs ra 0x8cfd0 x21 s6 s7 s8 s9 (wz pv) a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold regs in *;do 3 zstep;exact K. Qed.
  Lemma after pv b x21 a1 a2 a3 a4 a5 a6 a7 : 0<=pv<2^64 -> 0<=b<256 ->
   (forall y21 y0 y1 y2, (pv<>0 -> y21=wz (b mod 3)) ->
    regs ra (if pv=?0 then ClosePathAU.skip else ClosePathAU.dispatch) y21 (wz pv) s7 s8 s9 y0 y1 y2 a3 a4 a5 a6 a7) ->
   regs ra 0x8cfdc x21 (wz pv) s7 s8 s9 (wz b) a1 a2 a3 a4 a5 a6 a7.
  Proof.
   intros PR BR K. unfold regs in *. zstep. destruct (Z.eqb_spec pv 0) as [->|NE].
   - if_true. apply K;congruence.
   - brF_f G. clear G. do 8 zstep. SU_A33_walk.byte_mod33 b 3 BR. apply K;reflexivity.
  Qed.
End Branch.
