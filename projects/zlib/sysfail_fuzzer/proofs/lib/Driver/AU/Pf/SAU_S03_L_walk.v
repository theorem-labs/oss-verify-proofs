(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrL.
Context {rc : runConstT}.

Lemma SAU_tr_L0x : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAUS m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE ->
  mv_step_max v <= mv_budget v ->
  Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v))
                   x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_UNREACHED) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_LOOP_HEAD) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros VI VB V0 WF RV LE KQ. unfold lregs0SAU in *. unfold VSIZE in *.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  unfold SAU_LOOP_HEAD, SAU_UNREACHED in *. vat_open V0.
   
  zstep. zstep. zstep.
  brF_t K. clear K. apply ExecF.evtF_done. exact KQ.
Qed.
End TrL.
