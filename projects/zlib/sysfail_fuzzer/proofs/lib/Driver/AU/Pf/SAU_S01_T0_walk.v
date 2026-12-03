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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S11_XR_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_ENTRY : Z := (addr! (AddrAUS.f_target_run + 0)).
Definition SAU_T0_END : Z := (addr! (AddrAUS.f_target_run + 0x48)).

 
Definition t0_wrSAU (SPE : Z) : list (Z * Z) := [(SPE - SAU_TR_FRAME, SPE)].

 
Lemma land_m32_u64 : forall x, 0 <= x < 2^64 -> Z.land x (2^64 - 32) = Z.land x (-32).
Proof.
  intros x H. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 64) as [L | G].
  - f_equal. change (2^64 - 32) with ((-32) mod 2^64). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite <- (Z.mod_small x (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section TrT0.
Context {rc : runConstT}.



Lemma SAU_tr_T0 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE : Z)
    (w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SAU_TR_FRAME <= SPE -> AddrAUS.img_hi <= SPE - SAU_TR_FRAME -> SPE <= 2^47 ->
  ExecF.rng RNG (SPE - SAU_TR_FRAME) SAU_TR_FRAME ->
  rw_cells psegsAUS m (SPE - SAU_TR_FRAME) [C8 w0] ->
  rw_cells psegsAUS m (SPE - SAU_TR_SAVES) (sau_saves_cells j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1) ->
  mem_inv psegsAUS m ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SPE - SAU_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAUS m' (SPE - SAU_TR_SAVES) (sau_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     munch (t0_wrSAU SPE) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sau_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 (sau_tr_s1 SPE))
                x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_T0_END) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_ENTRY) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S00 S0 S1B RFR C0 SAV MI K.
  pose proof (munch_refl (t0_wrSAU SPE) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold t0_wrSAU, SAU_T_ENTRY, SAU_T0_END, SAU_TR_FRAME, SAU_TR_SAVES, sau_saves_cells in *.
  replace (SPE - 448) with (SPE + -448) in * by lia.
  replace (SPE - 104) with (SPE + -104) in * by lia.
   
  zstep. zstep.
   
  do 13 zstep.
   
  zstep. zstep. zstep.
  match goal with |- context [Z.land (SPE + -448) ?c] =>
    replace (Z.land (SPE + -448) c) with (sau_tr_s1 SPE)
      by (unfold sau_tr_s1, SAU_TR_FRAME; change c with (2^64 - 32); rewrite land_m32_u64 by lia; f_equal; lia)
  end.
  eapply K; eassumption.
Qed.
End TrT0.
