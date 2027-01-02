(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T4_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_AE_RA : Z := (addr! (AddrAUS.f_target_run + 0x28c)).
Definition SAU_AE : Z := (addr! (AddrAUS.f_tramp_alloc_extend + 0)).

 
Definition t5_wrSAU (SP : Z) : list (Z * Z) := [(SP + 64, SP + 72); (SP + 160, SP + 168)].

Section TrT5z.
Context {rc : runConstT}.



Lemma SAU_tr_T5z : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP : Z)
    (j64 j160 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SP -> SP + 184 <= 2^47 -> ExecF.rng RNG SP 184 ->
  rw_cells psegsAUS m (SP + 64) [C8 j64] -> rw_cells psegsAUS m (SP + 160) [C8 j160] ->
  rw_cells psegsAUS m (SP + 176) [C8 (Z_to_bv 64 0)] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SP + 64) [C8 x24] -> rw_cells psegsAUS m' (SP + 160) [C8 (Z_to_bv 64 SAU_RNG_XOR)] ->
     rw_cells psegsAUS m' (SP + 176) [C8 (Z_to_bv 64 0)] ->
     munch (t5_wrSAU SP) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 0) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_AE) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_00_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S0 S1B RS SL64 SL160 SL176 MI RIMG K.
  pose proof sau_tr_words as (W0 & _).
  pose proof (munch_refl (t5_wrSAU SP) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold t5_wrSAU, SAU_T_00_RA, SAU_T_AE_RA, SAU_AE, SAU_RNG_XOR_A, SAU_RNG_XOR in *.
   
  zstep. zstep. zstep. zstep.
  zstep. brF_t Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  zstep. brF_t Br. clear Br.
   
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT5z.
