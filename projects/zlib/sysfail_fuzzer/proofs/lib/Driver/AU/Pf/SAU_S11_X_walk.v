(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_X1 : Z := (addr! (AddrAUS.f_target_run + 0x101c)).

 
Definition xregs0SAU (SP GP SPE V FB RV : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 SP)
      x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 RV) (Z_to_bv 64 16) x20 (Z_to_bv 64 SHB) x22 (Z_to_bv 64 (shadow_of FB)) x24
      (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 (V + 576)) x28 x29 x30 x31.

Section TrX.
Context {rc : runConstT}.

 
Lemma SAU_tr_X : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (af : bool)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  rw_cells psegsAUS m (SP + 72) [C8 (Z_to_bv 64 (if af then 1 else 0))] -> ExecF.rng RNG SP 272 ->
  (forall y10 : word,
     ExecF.evtF psegsAUS RNG Q
       (MS (xregs0SAU SP GP SPE V FB (if af then 3 else 0) x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                      x20 x22 x24 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_X1) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_X) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SL RSL K. unfold lregs0SAU, xregs0SAU, SAU_X, SAU_X1 in *.
  destruct af; zstep; zstep; zstep; zstep;
    try (lazymatch goal with |- context [Z.land ?e 3] =>
           let w := eval vm_compute in (Z.land e 3) in change (Z.land e 3) with w end);
    first [ eapply K | (unfold mkR in K; eapply K) ].
Qed.
End TrX.
