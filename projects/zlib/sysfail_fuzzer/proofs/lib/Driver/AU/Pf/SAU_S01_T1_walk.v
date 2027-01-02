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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T0_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_SM_RA : Z := (addr! (AddrAUS.f_target_run + 0x7c)).
Definition SAU_SM5 : Z := (addr! (AddrAUS.f___asan_stack_malloc_5 + 0)).

 
Definition t1_wrSAU (SP : Z) : list (Z * Z) := [(SP + 144, SP + 184)].

Section TrT1.
Context {rc : runConstT}.



Lemma SAU_tr_T1 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP : Z)
    (j144 j152 j176 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SP -> SP + 184 <= 2^47 -> ExecF.rng RNG SP 184 ->
  rw_cells psegsAUS m (SP + 144) [C8 j144; C8 j152] -> rw_cells psegsAUS m (SP + 176) [C8 j176] ->
  rw_cells psegsAUS m SAU_TR_UAR_GOT [C8 (Z_to_bv 64 A_UAR)] -> rw_cells psegsAUS m A_UAR [C4 (Z_to_bv 64 1)] ->
  rw_cells psegsAUS m SAU_TR_SHB_GOT [C8 (Z_to_bv 64 A_SHVAR)] -> rw_cells psegsAUS m A_SHVAR [C8 (Z_to_bv 64 SHB)] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SP + 144) [C8 x12; C8 x13] -> rw_cells psegsAUS m' (SP + 176) [C8 x11] ->
     munch (t1_wrSAU SP) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_SM_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 SAU_TR_FKN) (Z_to_bv 64 A_SHVAR) (Z_to_bv 64 1) x13 x14 x15 x16 x17
                x18 x19 x20 (Z_to_bv 64 SHB) x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SM5) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T0_END) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S0 S1B RS SL1 SL2 G1 FL G2 SB MI RIMG K.
  pose proof sau_tr_words as (_ & _ & _ & _ & W1 & W2).
  pose proof (munch_refl (t1_wrSAU SP) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold t1_wrSAU, SAU_T0_END, SAU_T_SM_RA, SAU_SM5, SAU_TR_UAR_GOT, SAU_TR_SHB_GOT, A_UAR, A_SHVAR, SAU_TR_FKN in *.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  zstep. rewrite (sx32_small 1) by lia.
  zstep. zstep.
   
  zstep. brF_f Br. clear Br.
  zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT1.
