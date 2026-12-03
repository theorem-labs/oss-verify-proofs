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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Ltac shl8_20 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.



Lemma clamp20_sub : forall b0 b1, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.lor (b1 * 256) b0 -
  Z.lor ((Z.shiftl (Z.shiftr ((Z.shiftr ((Z.shiftl (Z.lor (b1 * 256) b0) 48) mod 18446744073709551616 * 4294770688) 64)
                              mod 18446744073709551616) 30) 14) mod 18446744073709551616)
        (Z.shiftr ((Z.shiftr ((Z.shiftl (Z.lor (b1 * 256) b0) 48) mod 18446744073709551616 * 4294770688) 64)
                   mod 18446744073709551616) 30)
  = (b1 * 256 + b0) mod 16385.
Proof.
  intros b0 b1 B0R B1R. rewrite (lor_shl8S b1 b0) by lia.
  assert (VR : 0 <= b1 * 256 + b0 < 65536) by lia.
  set (v := b1 * 256 + b0) in *; clearbody v; clear - VR.
  rewrite !Z.shiftl_mul_pow2 by lia; rewrite !Z.shiftr_div_pow2 by lia.
  assert (Q : (v * 2 ^ 48) mod 18446744073709551616 * 4294770688 / 2 ^ 64 mod 18446744073709551616 / 2 ^ 30
              = v / 16385) by (Z.div_mod_to_equations; lia).
  rewrite !Q.
  assert (C : v / 16385 = 0 \/ v / 16385 = 1 \/ v / 16385 = 2 \/ v / 16385 = 3) by (Z.div_mod_to_equations; lia).
  destruct C as [C|[C|[C|C]]]; rewrite C;
    (lazymatch goal with |- context [Z.lor ?a ?b] =>
       let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
    Z.div_mod_to_equations; lia.
Qed.
Lemma land65535_mod16385 : forall v, 0 <= v -> Z.land (v mod 16385) 65535 = v mod 16385.
Proof.
  intros v H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small.
  pose proof (Z.mod_pos_bound v 16385 ltac:(lia)). lia.
Qed.

Definition A20_ENTRY : Z := (addr! (AddrA.f_target_run + 0x12b4)).        
Definition A20_RET_WI : Z := (addr! (AddrA.f_target_run + 0x12c4)).       
Definition A20_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x1304)).    
Definition A20_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).         
Definition A20_R2 : Z := (addr! (AddrA.f_target_run + 0x3210)).           
Definition A20_R3 : Z := (addr! (AddrA.f_target_run + 0x324c)).           
Definition A20_ZS : Z := (addr! (AddrA.f_target_run + 0x32a0)).           
Definition A20_RET_INF : Z := (addr! (AddrA.f_target_run + 0x33a0)).      
Definition A_FLUSHES20 : Z := AddrA.d_dsl_step__flushes__61.              
Definition A20_RET_N1 : Z := (addr! (AddrA.f_target_run + 0x3408)).       
Definition A20_RET_R1 : Z := (addr! (AddrA.f_target_run + 0x3428)).       
Definition A_FMT63 : Z := AddrA.d___str__62.                              
Definition A_FMT104 : Z := AddrA.d___str__103.                            
Definition A20_RET_N2 : Z := (addr! (AddrA.f_target_run + 0x34b0)).       
Definition A20_RET_NM : Z := (addr! (AddrA.f_target_run + 0x34bc)).       
Definition A_FMT113 : Z := AddrA.d___str__112.                            
Definition A20_RET_N3 : Z := (addr! (AddrA.f_target_run + 0x35ac)).       
Definition A20_KEEP : Z := (addr! (AddrA.f_target_run + 0x3620)).         
Definition A_FMT115 : Z := AddrA.d___str__114.                            
Definition A_FMT64 : Z := AddrA.d___str__63.                              
Definition A_IHDR : Z := AddrA.d_ihdr.                                    
Definition A20_RET_R2 : Z := (addr! (AddrA.f_target_run + 0x35d4)).       
Definition A20_H2 : Z := (addr! (AddrA.f_target_run + 0x35d8)).           
Definition A20_RET_R3 : Z := (addr! (AddrA.f_target_run + 0x35f8)).       
Definition A20_H3 : Z := (addr! (AddrA.f_target_run + 0x35fc)).           
Definition A20_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x3638)).     
Definition A_FMT116 : Z := AddrA.d___str__115.                            
Definition A_FMT117 : Z := AddrA.d___str__116.                            
Definition A_FMT118 : Z := AddrA.d___str__117.                            
Definition A20_P514 : Z := AddrA.p_target_run__514.                       
Definition A20_P51C : Z := AddrA.p_target_run__51c.                       

Section Seg20.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                  
  Let SB : Z := Z.shiftr FB 3 + SHB.         

  


   
  Lemma a20A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w568 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m -> rw_cells psegs m (S1 + 568) [C8 w568] -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13 x14 x15
                                 x16 x17 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_inf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C568 R568 K. unfold A20_ENTRY, A20_RET_WI in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a20A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv sin sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A20_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A20_P514) (wz sin) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin <> 0 -> sout = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz sin) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin <> 0 -> sout <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz sin) (wz 8192) (wz 2)
                                 x14 x15 x16 x17 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR SIR SOR S0 S1H CP4 CP2 CI CO RP4 RP2 RIMG K0 KI KO KC.
    unfold A20_RET_WI, A20_EXIT, A20_RET_STAGE, A20_P514, A20_P51C in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x12c4))) by (cbn; lia).
     
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec sin 0) as [I0|I1].
      + subst sin. brF_f B1. try clear B1.
        zstep. exact (KI P1 eq_refl).
      + brF_t B1. try clear B1.
         
        zstep. zstep. zstep.
        destruct (Z.eq_dec sout 0) as [O0|O1].
        * subst sout. brF_f B2. try clear B2.
          zstep. exact (KO P1 I1 eq_refl).
        * brF_t B2. try clear B2.
           
          zstep. zstep. zstep. zstep. exact (KC P1 I1 O1).
  Qed.

  


  

  Lemma a20A_s3a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw : word) (v : vmc) (P : list byte)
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
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 (wz (u8_val v P)) y12 (wz (mv_frame_end v))
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) niw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_RET_STAGE, A20_R2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1304))) by (cbn; lia).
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

  

  Lemma a20A_s3b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 b0w (wz (u8_val v P * 256)) (wz (mv_frame_end v))
                                 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) x10 b0w x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_R2, A20_R3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep. zstep. shl8_20 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_20 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a20A_s3c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w b1w : word) (v : vmc)
      (P : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 b0w b1w y13 y14 (wz (u8_val v P mod 5)) x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_ZS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) x10 b0w b1w (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_R3, A20_ZS in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 5) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a20A_s3d : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni b0 b1 fl sin sout kf : Z) (opw : word)
      (w0 w8 w24 w32 : word) (j128 j136 j144 j160 j176 j248 : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x13 x14 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
    0 <= fl < 5 -> 0 < sin < 2^64 -> 0 < sout < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 488) [C8 (wz A20_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    u8ro psegs m (Z.shiftr (A_FLUSHES20 + 4 * fl) 3 + SHB) [Z_to_bv 8 kf] ->
    (kf = 0 \/ (1 <= kf <= 7 /\ (A_FLUSHES20 + 4 * fl) mod 8 + 3 < kf)) ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 128) [CB 8 j128; CB 8 j136; CB 8 j144] ->
    rw_cells psegs m (S1 + 160) [CB 8 j160] -> rw_cells psegs m (S1 + 176) [CB 8 j176] ->
    rw_cells psegs m (S1 + 248) [CB 8 j248] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    rng RNG (S1 + 128) 24 -> rng RNG (S1 + 160) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    rng RNG (S1 + 472) 24 ->
    rng RNG (Z.shiftr (A_FLUSHES20 + 4 * fl) 3 + SHB) 1 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 128, S1 + 152); (S1 + 160, S1 + 168);
                       (S1 + 176, S1 + 184); (S1 + 248, S1 + 256)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz sin); C4 (wz ni)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz sout); C4 (wz ((b1 * 256 + b0) mod 16385))] ->
       rw_cells psegs m' (S1 + 128) [C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))] ->
       rw_cells psegs m' (S1 + 160) [C8 (wz (pv + 8))] ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB))] ->
       rw_cells psegs m' (S1 + 248) [C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
       forall (y12 y13 y14 : word),
       evtF psegs RNG Q (MS (mkR (wz A20_RET_INF) (wz S1) x3 x4 (wz ni) x6 x7 x8 (wz S1) (wz pv) (wz (inf_flushA fl))
                                 y12 y13 y14 (wz fl) (wz (pv + 24)) (wz (Z.shiftr pv 3 + SHB)) opw (wz ni)
                                 (wz ((b1 * 256 + b0) mod 16385)) (wz pv) (wz (inf_flushA fl)) x23 (wz (pv + 32)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflate) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz ni) x6 x7 x8 (wz S1) x10 (wz b0) (wz (b1 * 256)) x13 x14 (wz fl) x16 x17
                              x18 x19 opw (wz pv) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_ZS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR B0R B1R FLR SIR SOR MI C488 C472 CI CO SHF KF C0 C24 SH0 SH8 SH24 SH32
      CS128 CS160 CS176 CS248 RIMG R0 RS0 RS128 RS160 RS176 RS248 RS472 RSF K.
    unfold A20_ZS, A20_RET_INF, A_FLUSHES20, A20_P514, A20_P51C in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_leA (AddrA.d_dsl_step__flushes__61 + 4 * fl) ltac:(lia)) as QF.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 128, S1 + 152); (S1 + 160, S1 + 168);
                            (S1 + 176, S1 + 184); (S1 + 248, S1 + 256)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
     
    zstep. zstep. zstep. zstep. brF_t0 G0. clear SH0. try clear RD.
    

    zstep. zstep. clear CI C488. zstep. zstep. zstep. zstep. zstep.
    sh1 SH8.
     
    zstep. zstep. brF_t0 G1. clear SH8. try clear RD0. zstep.
     
    sh1 SH24.
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2. clear SH24. try clear RD1.
    

    zstep. zstep. zstep. clear CO C472. zstep. zstep. zstep. zstep. zstep.
    sh1 SH32.
     
    zstep. zstep. brF_t0 G3. clear SH32. try clear RD2.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    

    rewrite (clamp20_sub b0 b1 B0R B1R).
     
    zstep. zstep.
    rewrite (land65535_mod16385 (b1 * 256 + b0)) by lia.
     
    zstep. zstep.
    replace (Z.shiftl fl 2) with (4 * fl) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    rewrite ?(Z.mod_small (AddrA.d_dsl_step__flushes__61 + 4 * fl) 18446744073709551616) by lia.
    set (FS := Z.shiftr (AddrA.d_dsl_step__flushes__61 + 4 * fl) 3 + SHB) in *.
    assert (FSR : 0 <= FS < 2 ^ 32) by (subst FS; lia).
    sh1 SHF.
     
    zstep. zstep.
    destruct KF as [K0|(K1 & K2)].
    - subst kf. brF_t0 G4.
       
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
    - rewrite (sxb_small kf) by lia.
      brF_f G4. try clear G4.
       
      zstep. zstep. zstep. zstep.
      rewrite (lts_land7p3_20 (AddrA.d_dsl_step__flushes__61 + 4 * fl) kf) by lia. cbn [negb]. zstep.
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
  Qed.

   
  Let sh (x : Z) : Z := Z.shiftr x 3 + SHB.

  

  Lemma a20A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni cap ao ai hn : Z) (rcw fw : word) (j152 j168 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 ->
    0 <= ao <= cap -> cap <= 16384 -> 0 <= ai < 2 ^ 32 -> 0 <= hn < 2 ^ 64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 176) [C8 (wz (sh (pv + 32)))] -> rw_cells psegs m (S1 + 248) [C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 152) [CB 8 j152] ->
    rw_cells psegs m (S1 + 168) [CB 8 j168] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> rw_cells psegs m (pv + 32) [C4 (wz ao)] ->
    u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 152) 8 -> rng RNG (S1 + 168) 16 -> rng RNG (S1 + 248) 8 ->
    rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 152, S1 + 160); (S1 + 168, S1 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 152) [C8 (wz (pv + 32))] -> rw_cells psegs m' (S1 + 168) [C8 rcw] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_N1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT63)
                                 (wz (DslZlib.WB_OF hn)) fw (wz ni) (wz cap) rcw (wz ai) x18 (wz ni) rcw (wz pv) fw x23
                                 (wz (cap - ao)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz ni) (wz cap) (wz pv) fw x23 (wz (pv + 32)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_INF)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR AOR CAPR AIR HR MI C176 C248 C568 C152 C168 C8' C32 SH8 SH32
      R0 RS0 R152 R168 R248 R568 K.
    unfold A20_RET_INF, A20_RET_N1, A_FMT63, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x33a0))) by (cbn; lia).
    pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
    pose proof (munch_refl [(S1 + 152, S1 + 160); (S1 + 168, S1 + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep. sh1 SH32. zstep. zstep. zstep. brF_t0 G0.
     
    zstep. zstep. rewrite (sx32_small ao) by lia.
     
    zstep. sh1 SH8. zstep. zstep. zstep. brF_t0 G1.
    

    do 14 zstep.
    rewrite (bv_swrap_small 32 (cap - ao)) by (change (bv_half_modulus 32) with (2^31)%Z; lia).
    rewrite (Z.mod_small (cap - ao) 18446744073709551616) by lia. rewrite (Z.mod_small (cap - ao) 4294967296) by lia.
    rewrite (wb_of_byteA hn HR).
    replace (zx32 (wz ai)) with (wz ai) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    eapply K; eassumption.
  Qed.

  

  Lemma a20A_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sout : Z) (rcw pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 < sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_R1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT104) rcw (wz sout) pw
                              x15 x16 x17 x18 x19 rcw x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rcw x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SOR S0 SH C472 CO R472 RIMG K.
    unfold A20_RET_N1, A20_RET_R1, A_FMT104, A20_P51C in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3408))) by (cbn; lia).
    

    do 8 zstep. exact K.
  Qed.

  

  Lemma a20A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n88 : Z) (opw w16 w40 w96 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= n88 < 2^31 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    ro_cells psegs m (pv + 16) [C8 w16] -> ro_cells psegs m (pv + 40) [C8 w40] ->
    ro_cells psegs m (pv + 88) [C4 (wz n88)] -> ro_cells psegs m (pv + 96) [C8 w96] ->
    u8ro psegs m (sh (pv + 16)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 40)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 96)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 88)) [Z_to_bv 8 0] ->
    rng RNG pv 112 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_N2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT113) w16 w40 w96
                              (wz n88) x16 x17 opw x19 opw (wz pv) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              opw x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH DTR C456 C16 C40 C88 C96 SH16 SH40 SH96 SH88 R0 RS0 R456 K.
    unfold A20_RET_R1, A20_RET_N2, A_FMT113, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0.
    pose proof (shr3_rng14_20 pv 16 ltac:(lia) ltac:(lia)) as G16. pose proof (shr3_rng14_20 pv 40 ltac:(lia) ltac:(lia)) as G40.
    pose proof (shr3_rng14_20 pv 88 ltac:(lia) ltac:(lia)) as G88. pose proof (shr3_rng14_20 pv 96 ltac:(lia) ltac:(lia)) as G96.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3428))) by (cbn; lia).
    sh1 SH16. sh1 SH40. sh1 SH88. sh1 SH96.
     
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G3.
     
    zstep. rewrite (sx32_small n88) by lia. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma a20A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A20_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A20_RET_N2, A20_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x34b0))) by (cbn; lia).
     
    zstep. zstep. zstep. exact K.
  Qed.

  

  Definition hblk20 (hp : Z) : Prop :=
    ((AddrA.img_hi <= hp /\ hp + 80 <= SHB - 0x1000) \/ (HIGHMEM_LO <= hp /\ hp + 80 <= 2 ^ 47))
    /\ (Z.shiftr hp 3 + SHB + 10 <= hp \/ hp + 80 <= Z.shiftr hp 3 + SHB)
    /\ (hp + 80 <= S1 - 16 \/ S1 + 704 <= hp)
    /\ (Z.shiftr hp 3 + SHB + 10 <= S1 - 16 \/ S1 + 704 <= Z.shiftr hp 3 + SHB).

  

  Lemma a20A_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (hp n0 n16 n20 n32 n68 n72 : Z) (w8 : word) (k0 k8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= hp < 2^64 -> (hp <> 0 -> hblk20 hp) -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    -2^31 <= n0 < 2^31 -> -2^31 <= n16 < 2^31 -> -2^31 <= n20 < 2^31 -> -2^31 <= n32 < 2^31 ->
    -2^31 <= n68 < 2^31 -> -2^31 <= n72 < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rw_cells psegs m A_IHDR [C8 (wz hp)] ->
    rw_cells psegs m (S1 - 16) [CB 8 k0; CB 8 k8] ->
    (hp <> 0 -> rw_cells psegs m hp [C4 (wz n0)] /\ rw_cells psegs m (hp + 8) [C8 w8]
                /\ rw_cells psegs m (hp + 16) [C4 (wz n16); C4 (wz n20)] /\ rw_cells psegs m (hp + 32) [C4 (wz n32)]
                /\ rw_cells psegs m (hp + 68) [C4 (wz n68); C4 (wz n72)]
                /\ u8ro psegs m (sh hp) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 8)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 16)) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 20)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 32)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 68)) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 72)) [Z_to_bv 8 0]
                /\ rng RNG hp 80 /\ rng RNG (sh hp) 10) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 -> rng RNG (S1 - 16) 16 ->
    (hp = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_KEEP) fc None m (seg_rom psegs))) ->
    (forall m', hp <> 0 -> munch [(S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 (wz n32); C8 (wz n68)] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_N3) (wz (S1 - 16)) x3 x4 (wz n68) x6 x7 x8 (wz S1) (wz vA)
                                 (wz A_FMT115) (wz A_FMT64) (wz n72) (wz n0) w8 (wz n16) (wz n20)
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HPR HB S0 SH N0R N16R N20R N32R N68R N72R MI C376 CIH CSP CH RIMG R376 RSP K0 K.
    unfold A20_RET_NM, A20_RET_N3, A20_KEEP, A_FMT115, A_FMT64, A_IHDR, sh in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x34bc))) by (cbn; lia).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec hp 0) as [HZ|HN].
    - subst hp. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      destruct (HB HN) as (PR & PS & PF & PFS). unfold HIGHMEM_LO in PR.
      destruct (CH HN) as (C0 & C8' & C16 & C32 & C68 & SH0 & SH8 & SH16 & SH20 & SH32 & SH68 & SH72 & RH & RSH).
      clear HB CH.
      assert (P0 : 0 <= hp) by lia. assert (PH : hp + 80 <= 2 ^ 47) by lia.
      pose proof (shr3_leA hp ltac:(lia)) as Q0. pose proof (shr3_rngA hp 8 ltac:(lia) ltac:(lia)) as G8.
      pose proof (shr3_rngA hp 16 ltac:(lia) ltac:(lia)) as G16. pose proof (shr3_rngA hp 20 ltac:(lia) ltac:(lia)) as G20.
      pose proof (shr3_rngA hp 32 ltac:(lia) ltac:(lia)) as G32. pose proof (shr3_rngA hp 68 ltac:(lia) ltac:(lia)) as G68.
      pose proof (shr3_rngA hp 72 ltac:(lia) ltac:(lia)) as G72.
      pose proof (munch_refl [(S1 - 16, S1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      sh1 SH0. sh1 SH8. sh1 SH16. sh1 SH20. sh1 SH32. sh1 SH68. sh1 SH72.
       
      zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
       
      zstep. zstep. zstep. zstep. rewrite (sx32_small n72) by lia. zstep. brF_t0 G1.
       
      zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
       
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n0) by lia. zstep. zstep. brF_t0 G3.
       
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n16) by lia. zstep. brF_t0 G4.
       
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n20) by lia. zstep. brF_t0 G5.
       
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n32) by lia. zstep. brF_t0 G6.
      

      zstep. rewrite (sx32_small n68) by lia.
      zstep. replace (S1 + -16) with (S1 - 16) by lia.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
  Qed.

   
  Local Ltac ihdr_lit20 :=
    repeat match goal with H : rw_cells _ _ (AddrA.d_ihdr + ?o) _ |- _ =>
      let a := eval cbv in (AddrA.d_ihdr + o) in change (AddrA.d_ihdr + o) with a in H end.

  

  Lemma a20A_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e1 l1 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e1 < 2^64 -> 0 <= l1 < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] ->
    rw_cells psegs m (A_IHDR + 8) [C8 (wz e1)] -> rw_cells psegs m (A_IHDR + 32) [C4 (wz l1)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 ->
    (e1 = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_H2) fc None m (seg_rom psegs))) ->
    (e1 <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_R2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT116) (wz 0) (wz e1)
                                 (wz l1) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros E1R L1R S0 SH C376 CE CL RIMG R376 K0 K1.
    unfold A20_RET_N3, A20_RET_R2, A20_H2, A_FMT116, A_IHDR in *. ihdr_lit20.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35ac))) by (cbn; lia).
     
    zstep.
    try (replace (S1 - 16 + 16) with S1 by lia).
    zstep. zstep. zstep.
    destruct (Z.eq_dec e1 0) as [EZ|EN].
    - subst e1. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l1)) with (wz l1) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

   
  Lemma a20A_s9r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rng RNG (S1 + 376) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H2) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C376 R376 K. unfold A20_RET_R2, A20_H2, A_IHDR in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35d4))) by (cbn; lia).
     
    zstep. exact K.
  Qed.

  

  Lemma a20A_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e l : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e < 2^64 -> 0 <= l < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (A_IHDR + 16) [C8 (wz e)] -> rw_cells psegs m (A_IHDR + 36) [C4 (wz l)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (e = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_H3) fc None m (seg_rom psegs))) ->
    (e <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_R3) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT117) (wz 0) (wz e)
                                 (wz l) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ER LR S0 SH CE CL RIMG K0 K1.
    unfold A20_H2, A20_H3, A20_RET_R3, A_FMT117, A_IHDR in *. ihdr_lit20.
     
    zstep. zstep.
    destruct (Z.eq_dec e 0) as [EZ|EN].
    - subst e. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l)) with (wz l) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

   
  Lemma a20A_s10r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rng RNG (S1 + 376) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H3) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C376 R376 K. unfold A20_RET_R3, A20_H3, A_IHDR in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35f8))) by (cbn; lia).
     
    zstep. exact K.
  Qed.

  

  Lemma a20A_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e l : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e < 2^64 -> 0 <= l < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] ->
    rw_cells psegs m (A_IHDR + 24) [C8 (wz e)] -> rw_cells psegs m (A_IHDR + 40) [C4 (wz l)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 ->
    (e = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_KEEP) fc None m (seg_rom psegs))) ->
    (e <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT118) (wz 0) (wz e)
                                 (wz l) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ER LR S0 SH C376 CE CL RIMG R376 K0 K1.
    unfold A20_H3, A20_KEEP, A_FMT118, A_IHDR in *. ihdr_lit20.
     
    zstep. zstep.
    destruct (Z.eq_dec e 0) as [EZ|EN].
    - subst e. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l)) with (wz l) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

   
  Lemma a20A_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sout : Z) (pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 < sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz sout) pw
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SOR S0 SH C472 CO R472 RIMG K.
    unfold A20_KEEP, A20_RET_KEEP, A20_P51C in *.
     
    do 6 zstep. exact K.
  Qed.

  

  Lemma a20A_s13 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcv : Z)
      (w0 w8 w24 w32 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= rcv < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 128) [C8 (wz (sh (pv + 24))); C8 (wz (sh pv)); C8 (wz (pv + 24))] ->
    rw_cells psegs m (S1 + 152) [C8 (wz (pv + 32)); C8 (wz (pv + 8)); C8 (wz rcv); C8 (wz (sh (pv + 32)))] ->
    rw_cells psegs m (S1 + 248) [C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (sh pv) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 24)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 128) 56 -> rng RNG (S1 + 248) 8 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 y11 y12 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 (wz (pv + 32)) (wz (pv + 24))
                                 (wz (sh (pv + 24))) x16 x17 x18 x19 x20 (wz pv) x22 x23 (wz (push_res20 rcv)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_KEEP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH RR MI C128 C152 C248 C0 C24 SH0 SH8 SH24 SH32 R0 RS0 R128 R248 K.
    unfold A20_RET_KEEP, A20_EXIT, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3638))) by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
     
    zstep. zstep. zstep. brF_t0 G0. zstep.
    sh1 SH8.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G1. zstep.
    sh1 SH24.
     
    zstep. zstep. brF_t0 G2. zstep.
    sh1 SH32.
    

    zstep. zstep. zstep. brF_t0 G3. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(push_res20_eq rcv RR).
    eapply K; eassumption.
  Qed.
End Seg20.
