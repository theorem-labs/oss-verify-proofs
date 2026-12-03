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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_X2 : Z := (addr! (AddrAUS.f_target_run + 0x1058)).

 
Definition sau_saves_cells (s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1 : word) : list cell :=
  [C8 s27; C8 s26; C8 s25; C8 s24; C8 s23; C8 s22; C8 s21; C8 s20; C8 s19; C8 s18; C8 s9; C8 s8; C8 s1].

Section TrXR.
Context {rc : runConstT}.



Lemma SAU_tr_XR : forall (RNG : footprint) (Q : machine_state -> Prop) (SPE RV : Z)
    (s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SAU_TR_FRAME <= SPE -> SPE <= 2^64 ->
  rw_cells psegsAUS m (SPE - SAU_TR_SAVES) (sau_saves_cells s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1) ->
  rng RNG (SPE - SAU_TR_SAVES) SAU_TR_SAVES ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR s1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 s8 s9 (Z_to_bv 64 RV) x11 x12 x13 x14 x15 x16 x17
             s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 x28 x29 x30 x31)
        F (ret_pc s1) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) x9 x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 RV) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_X2) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SP0 SP1 SAV RSAV K. unfold SAU_X2, SAU_TR_FRAME, SAU_TR_SAVES, sau_saves_cells in *.
  replace (SPE - 104) with (SPE + -104) in SAV by lia.
  zstep. zstep.
  do 13 zstep.
  zstep. zstep.
  eapply K.
Qed.
End TrXR.
