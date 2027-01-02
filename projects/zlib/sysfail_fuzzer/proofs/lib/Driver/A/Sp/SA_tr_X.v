(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SA_X1 : Z := (addr! (AddrAS.f_target_run + 0x17ac)).

 
Definition xregsS (GP SPE S1 V FB RV : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 RV) x19 x20 x21 (Z_to_bv 64 SA_FNV_BASIS) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V)
      (Z_to_bv 64 (V + 192)) (Z_to_bv 64 1) x28 x29 x30 x31.

Section TrX.
Context {rc : runConstT}.

 
Lemma SA_tr_X : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (af : bool)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  rw_cells psegsAS m (S1 + SA_TR_SLOT_AF) [C8 (Z_to_bv 64 (if af then 1 else 0))] -> rng RNG S1 408 ->
  (forall y10 : word,
     ExecF.evtF psegsAS RNG Q (MS (xregsS GP SPE S1 V FB (if af then 3 else 0) x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                                           x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_X1) fc None m (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_X) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros SL RSL K. unfold lregs0S, xregsS, SA_X, SA_X1, SA_TR_SLOT_AF in *.
  destruct af; zstep; zstep; zstep; zstep;
    try (lazymatch goal with |- context [Z.land ?e 3] =>
           let w := eval vm_compute in (Z.land e 3) in change (Z.land e 3) with w end);
    first [ eapply K | (unfold mkR in K; eapply K) ].
Qed.
End TrX.
