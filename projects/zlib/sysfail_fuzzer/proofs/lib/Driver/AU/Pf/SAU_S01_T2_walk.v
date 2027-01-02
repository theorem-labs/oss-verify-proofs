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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T1_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_SHL : Z := (addr! (AddrAUS.f_target_run + 0xe0)).

 
Definition t2_wrSAU (SP FB : Z) : list (Z * Z) := [(SP + 312, SP + 320); (FB, FB + 24)].

Section TrT2.
Context {rc : runConstT}.



Lemma SAU_tr_T2 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP FB : Z)
    (jfr h0 h1 h2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SP -> SP + 320 <= 2^47 -> ExecF.rng RNG SP 320 ->
  AddrAUS.img_hi <= FB -> FB + 24 <= 2^47 -> ExecF.rng RNG FB 24 ->
  (FB + 24 <= SP + 312 \/ SP + 320 <= FB) ->
  rw_cells psegsAUS m (SP + 312) [C8 jfr] ->
  rw_cells psegsAUS m FB [C8 h0; C8 h1; C8 h2] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SP + 312) [C8 (Z_to_bv 64 FB)] ->
     rw_cells psegsAUS m' FB fkhdrSAU_cells ->
     munch (t2_wrSAU SP FB) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (-15)) (Z_to_bv 64 SAU_TR_DESC) (Z_to_bv 64 SAU_TARGET_RUN) x13 x14 x15 x16 x17
                x18 (Z_to_bv 64 FB) (Z_to_bv 64 FB) (Z_to_bv 64 SHB) x22 (Z_to_bv 64 (shadow_of FB))
                x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_T_SHL) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 FB) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_SM_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S0 S1B RS F0 F1B RF D1 SL HD MI RIMG K.
  pose proof sau_tr_words as (_ & _ & _ & _ & _ & _ & W3 & W4).
  pose proof (munch_refl (t2_wrSAU SP FB) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (FNZ : FB <> 0) by lia.
  unfold t2_wrSAU, SAU_T_SM_RA, SAU_T_SHL, fkhdrSAU_cells, SAU_TR_MAGIC, SAU_DS_MAGIC, SAU_TR_DESC,
         SAU_TARGET_RUN, shadow_of, SHB in *.
   
  zstep. zstep. zstep.
  zstep. brF_t Br. clear Br.
   
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
  zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT2.
