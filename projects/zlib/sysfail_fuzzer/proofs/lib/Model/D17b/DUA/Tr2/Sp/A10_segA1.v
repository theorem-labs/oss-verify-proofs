(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_tr_20A.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Ltac shl8_10 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.

Definition A10_ENTRY : Z := (addr! (AddrA.f_target_run + 0x15e8)).       
Definition A10_RET_WD : Z := (addr! (AddrA.f_target_run + 0x15f8)).      
Definition A10_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x1638)).   
Definition A10_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).        
Definition A10_P508 : Z := AddrA.p_target_run__514.                     
Definition A10_P510 : Z := AddrA.p_target_run__51c.                     
Definition A10_K1 : Z := (addr! (AddrA.f_target_run + 0x36a8)).          
Definition A10_K2 : Z := (addr! (AddrA.f_target_run + 0x36e4)).          
Definition A10_K3 : Z := (addr! (AddrA.f_target_run + 0x374c)).          
Definition A10_RET_DEFL : Z := (addr! (AddrA.f_target_run + 0x3848)).    
Definition A_FLUSHES10 : Z := AddrA.d_dsl_step__flushes.                 

Section Seg10.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

  


   
  Lemma a10o_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A10_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C568 MI S0 S1H R568 K. unfold A10_ENTRY, A10_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a10o_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DI DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 -> 0 < DI < 2 ^ 64 -> 0 < DO < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A10_P508)] -> rw_cells psegs m (S1 + 472) [C8 (wz A10_P510)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A10_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 1)
                                 x14 x15 x16 x17 x18 (wz pv) x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DIR DOR S0 S1H CP4 CP2 CI CO RP4 RP2 RIMG KS KC.
    unfold A10_RET_WD, A10_EXIT, A10_RET_STAGE, A10_P508, A10_P510 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x15f8))) by (cbn; lia).
     
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. brF_t B1. try clear B1.
       
      zstep. zstep. zstep. brF_t B2. try clear B2.
       
      zstep. zstep. zstep. zstep. exact (KC P1).
  Qed.

  


  

  Lemma a10o_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (u8_val v P)) y12 (wz (mv_frame_end v))
                                 x14 x15 x16 niw x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) niw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A10_RET_STAGE, A10_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1638))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a10o_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x14 x15 x16 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 b0w (wz (u8_val v P * 256)) (wz (mv_frame_end v))
                                 y14 x15 x16 niw x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_K2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 b0w x12 (wz (mv_frame_end v)) x14 x15 x16 niw
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A10_K1, A10_K2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep. zstep. shl8_10 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_10 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a10o_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w b1w : word) (v : vmc)
      (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 b0w b1w y13 y14 (wz (u8_val v P mod 7)) x16 niw
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_K3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 b0w b1w (wz (mv_frame_end v)) x14 x15 x16 niw
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_K2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A10_K2, A10_K3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 7.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 7.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 7) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a10o_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni b0 b1 fl DI DO kf : Z)
      (w0 w8 w24 w32 : word) (j136 j144 j152 j160 j168 j176 j248 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x16 x18 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
    0 <= fl < 7 -> 0 < DI < 2^64 -> 0 < DO < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 488) [C8 (wz A10_P508)] -> rw_cells psegs m (S1 + 472) [C8 (wz A10_P510)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    u8ro psegs m (Z.shiftr (A_FLUSHES10 + 4 * fl) 3 + SHB) [Z_to_bv 8 kf] ->
    (kf = 0 \/ (1 <= kf <= 7 /\ (A_FLUSHES10 + 4 * fl) mod 8 + 3 < kf)) ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 136) [CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176] ->
    rw_cells psegs m (S1 + 248) [CB 8 j248] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    rng RNG (S1 + 136) 48 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 472) 24 ->
    rng RNG (Z.shiftr (A_FLUSHES10 + 4 * fl) 3 + SHB) 1 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 136, S1 + 184); (S1 + 248, S1 + 256)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz DI); C4 (wz ni)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz DO); C4 (wz ((b1 * 256 + b0) mod 16385))] ->
       rw_cells psegs m' (S1 + 136) [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24)); C8 (wz ni); C8 (wz (pv + 8));
                                     C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
       rw_cells psegs m' (S1 + 248) [C8 (wz (pv + 32))] ->
       forall (y12 y13 y14 : word),
       evtF psegs RNG Q (MS (mkR (wz A10_RET_DEFL) (wz S1) x3 x4 (wz (pv + 24)) (wz (Z.shiftr pv 3 + SHB)) x7 x8 (wz S1)
                                 (wz pv) (wz fl) y12 y13 y14 (wz fl) (wz (pv + 32)) (wz ni)
                                 (wz fl) (wz pv) x20 (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz SHB) x23
                                 (wz ((b1 * 256 + b0) mod 16385)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflate) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz b0) (wz (b1 * 256)) x13 x14 (wz fl) x16 (wz ni)
                              x18 (wz pv) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR B0R B1R FLR DIR DOR MI C488 C472 CI CO SHF KF C0 C24 SH0 SH8 SH24 SH32
      CS136 CS248 RIMG R0 RS0 RS136 RS248 RS472 RSF K.
    unfold A10_K3, A10_RET_DEFL, A_FLUSHES10, A10_P508, A10_P510 in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_leA (AddrA.d_dsl_step__flushes + 4 * fl) ltac:(lia)) as QF.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 136, S1 + 184); (S1 + 248, S1 + 256)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
     
    zstep. zstep. zstep. zstep. brF_t0 G0. clear SH0. try clear RD.
    

    zstep. zstep. clear CI C488. zstep. zstep. zstep. zstep. zstep.
    sh1 SH8.
     
    zstep. zstep. brF_t0 G1. clear SH8. try clear RD0. zstep.
     
    sh1 SH24.
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2. clear SH24. try clear RD1.
     
    zstep. zstep. clear CO C472. zstep. zstep. zstep. zstep. zstep.
    sh1 SH32.
     
    zstep. zstep. brF_t0 G3. clear SH32. try clear RD2.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep.
     
    rewrite (A_tr_20A.clamp20_sub b0 b1 B0R B1R).
     
    zstep. zstep.
    rewrite (A_tr_20A.land65535_mod16385 (b1 * 256 + b0)) by lia.
     
    zstep. zstep. zstep.
    replace (Z.shiftl fl 2) with (4 * fl) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    rewrite ?(Z.mod_small (AddrA.d_dsl_step__flushes + 4 * fl) 18446744073709551616) by lia.
    set (FS := Z.shiftr (AddrA.d_dsl_step__flushes + 4 * fl) 3 + SHB) in *.
    assert (FSR : 0 <= FS < 2 ^ 32) by (subst FS; lia).
    sh1 SHF.
     
    zstep. zstep.
    destruct KF as [K0|(K1 & K2)].
    - subst kf. brF_t0 G4.
       
      assert (C7 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
      destruct C7 as [E|[E|[E|[E|[E|[E|E]]]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
    - rewrite (sxb_small kf) by lia.
      brF_f G4. try clear G4.
       
      zstep. zstep. zstep. zstep.
      rewrite (lts_land7p3_20 (AddrA.d_dsl_step__flushes + 4 * fl) kf) by lia. cbn [negb]. zstep.
      assert (C7 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
      destruct C7 as [E|[E|[E|[E|[E|[E|E]]]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
  Qed.
End Seg10.
