(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_inlrdV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_A1_ENTRY : Z := (addr! (AddrA.f_target_run + 0x117c)).       
Definition A_A1_RET_STG : Z := (addr! (AddrA.f_target_run + 0x11b4)).     
Definition A_A1_RET_CB : Z := (addr! (AddrA.f_target_run + 0x11bc)).      
Definition A_A1_RET_C : Z := (addr! (AddrA.f_target_run + 0x4254)).       
Definition A_A1_RET_C2 : Z := (addr! (AddrA.f_target_run + 0x4270)).      
Definition A_A1_NOTE : Z := (addr! (AddrA.f_target_run + 0x4274)).        
Definition A_A1_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x428c)).    
Definition A_A1_RET_REPORT : Z := (addr! (AddrA.f_target_run + 0x42bc)).  
Definition A_A1_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x42d4)).    
Definition A_A1_X5C4 : Z := (addr! (AddrA.f_target_run + 0x42d8)).        
Definition A_A1_X5E0 : Z := (addr! (AddrA.f_target_run + 0x42f4)).        
Definition A_A1_X5E4 : Z := (addr! (AddrA.f_target_run + 0x42fc)).        
Definition A_A1_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).        
Definition A_FMT_compressA : Z := AddrA.d___str__38.                      
Definition A_W_compressA : Z := AddrA.d___str__39.                        
Definition A_FMT_compress_failA : Z := AddrA.d___str__40.                 
Definition A_A1_C : Z := (addr! (AddrA.f_target_run + 0x4248)).           
Definition A_A1_C2 : Z := (addr! (AddrA.f_target_run + 0x4260)).          
Definition A_A1_P514 : Z := AddrA.p_target_run__514.                      
Definition A_A1_P51C : Z := AddrA.p_target_run__51c.                      
Definition A_A1_K1 : Z := (addr! (AddrA.f_target_run + 0x4078)).          
Definition A_A1_CLAMP : Z := (addr! (AddrA.f_target_run + 0x40d0)).       
Definition A_A1_U16 : Z := (addr! (AddrA.f_target_run + 0x4098)).         
Definition A_A1_U16B : Z := (addr! (AddrA.f_target_run + 0x40e4)).        
Definition A_A1_U16C : Z := (addr! (AddrA.f_target_run + 0x4120)).        
Definition A_A1_DL : Z := (addr! (AddrA.f_target_run + 0x4150)).          
Definition A_A1_LV : Z := (addr! (AddrA.f_target_run + 0x4158)).          
Definition A_A1_F2 : Z := (addr! (AddrA.f_target_run + 0x41d0)).          
Definition A_A1_T2 : Z := (addr! (AddrA.f_target_run + 0x4214)).          

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                  
  Let SB : Z := Z.shiftr FB 3 + SHB.         
  Let DL : Z := FB + 32.                     

  


   
  Lemma a1A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_CB) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compressBound) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_STG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_STG, A_A1_RET_CB in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x11b4))) by (cbn; lia).
     
    zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw lw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_compressA) lw
                              nw x14 x15 x16 x17 nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_NOTE, A_A1_RET_NOTE, A_FMT_compressA in *.
     
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_x5e4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] -> rng RNG (SB + 4) 1 ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C4 R4 K. unfold A_A1_X5E4, A_A1_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 4, Z.shiftr FB 3 + SHB + 5)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a1A_x5e0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] ->
    rng RNG (SB + 4) 1 ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x21 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB MI C4 R4 K. unfold A_A1_X5E0 in *.
     
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      eapply (a1A_x5e4 Q RNG m b4); [exact AMB| exact MI| exact C4| exact R4|].
      intros m' MU WM MI' C4'. exact (K m' MU WM MI' C4').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      eapply (a1A_x5e4 Q RNG m b4); [exact AMB| exact MI| exact C4| exact R4|].
      intros m' MU WM MI' C4'. exact (K m' MU WM MI' C4').
  Qed.

   
   
   

  

  Lemma a1A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (DI DO : Z) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DI < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] ->
    rw_cells psegs m (S1 + 488) [C8 (wz A_A1_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] ->
    ro_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    (SB + 5 <= S1 + 472 \/ S1 + 496 <= SB + 4) ->
    rng RNG (SB + 4) 1 -> rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A_A1_RET_STG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 1)
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DIR DOR AMB S0 S1H MI C4 C464 C448 CI CO SEPS R4 R464 R448 RIMG K.
    unfold A_A1_ENTRY, A_A1_RET_STG, A_A1_P514, A_A1_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 4, Z.shiftr FB 3 + SHB + 5)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. brF_t G0. try clear G0.
     
    zstep. zstep. zstep. brF_t G1. try clear G1.
     
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a1A_c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_C) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz DL) x12 nw x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compress) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C192 R192 K. unfold A_A1_C, A_A1_RET_C in *. subst DL.
     
    zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_c2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw lw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_C2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz DL) x12 nw lw x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compress2) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_C2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C192 R192 K. unfold A_A1_C2, A_A1_RET_C2 in *. subst DL.
     
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_rc : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (-1)) rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_C)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_C, A_A1_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4254))) by (cbn; lia).
     
    zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_rc2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_C2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_C2, A_A1_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4270))) by (cbn; lia).
     
    zstep. exact K.
  Qed.

  

  Lemma a1A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv dl DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= dl < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (z10 z14 : word), rcv <> 0 \/ 16384 < dl ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) z10 x11 x12 x13 z14 x15 x16 x17
                                 x18 x19 (wz rcv) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_X5C4) fc None m (seg_rom psegs))) ->
    (rcv = 0 -> dl <= 16384 ->
       evtF psegs RNG Q (MS (mkR (wz A_A1_RET_REPORT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_compressA) (wz 0)
                                 (wz DO) (wz dl) x15 x16 x17 (wz A_A1_P51C) x19 (wz rcv) x21 x22 (wz SB) x24 x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz rcv) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR DLR DOR AMB S0 S1H CDL C192 C448 CO RDL R192 R448 RIMG KE KR.
    unfold A_A1_RET_NOTE, A_A1_RET_REPORT, A_A1_X5C4, A_A1_P51C, A_W_compressA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x428c))) by (cbn; lia).
     
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f G0. try clear G0.
       
      zstep. zstep. zstep. zstep.
      destruct (Z_le_gt_dec dl 16384) as [LE|GT].
      + brF_f G1. try clear G1.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        exact (KR eq_refl LE).
      + brF_t G1. try clear G1. apply KE. right. lia.
    - brF_t G0. try clear G0. apply KE. left. exact R1.
  Qed.

   
  Lemma a1A_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= dl < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 2) (wz DO) (wz dl)
                              x14 x15 x16 x17 (wz A_A1_P51C) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27
                              x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz A_A1_P51C) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_REPORT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DLR DOR AMB S0 S1H CDL C192 CO RDL R192 RIMG K.
    unfold A_A1_RET_REPORT, A_A1_RET_KEEP, A_A1_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x42bc))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a1A_s8r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_KEEP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_KEEP, A_A1_X5E0 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x42d4))) by (cbn; lia).
     
    zstep. exact K.
  Qed.

  

  Lemma a1A_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl : Z) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= dl < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_X5E0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_compress_failA) rw
                              (wz dl) x14 x15 x16 x17 x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5C4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DLR AMB S0 S1H CDL C192 RDL R192 K.
    unfold A_A1_X5C4, A_A1_X5E0, A_FMT_compress_failA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
   
   

  

  Lemma a1A_f1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cbw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v ->
    (forall (m' : mem) (y11 y12 y13 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) cbw y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) cbw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_CB)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK K. unfold A_A1_RET_CB, A_A1_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x11bc))) by (cbn; lia).
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
    unfold flag_fill_vmc in K.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    - brF_t K1. clear K1.
       
      zstep. zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_t K2. clear K2.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
           
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      +  
        brF_f K2. clear K2. zstep. zstep. zstep. zstep. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_f K1. clear K1. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a1A_t1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    (forall (m' : mem) (y12 y13 : word), Z.land (mv_bits w) 1 <> 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_nbits w - 1)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_CLAMP) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y12 y13 : word), Z.land (mv_bits w) 1 = 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_nbits w - 1)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI BR NR RV FV KB1 KB0.
    unfold A_A1_K1, A_A1_CLAMP, A_A1_U16, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LB : 0 <= Z.land (mv_bits w) 1 < 2).
    { pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E1. change (Z.ones 1) with 1 in E1. rewrite E1.
      change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. }
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
    zstep. zstep. zstep.
    rewrite ?(swrap32_id (mv_nbits w + -1)) by lia.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
     
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in KB1, KB0 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [B0|B1].
    - brF_f G. try clear G.
      eapply KB0; [exact B0| vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t G. try clear G.
      eapply KB1; [exact B1| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

   
  Lemma a1A_clamp : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cb : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= cb < 2^64 ->
    (forall (y12 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.min cb 16384)) x11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_DL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz cb) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CR K. unfold A_A1_CLAMP, A_A1_DL in *.
     
    zstep. zstep.
    destruct (Z.ltb_spec cb 16384) as [LT|GE].
    - brF_t G. try clear G. rewrite Z.min_l in K by lia. exact (K _).
    - brF_f G. try clear G.
       
      zstep. zstep. rewrite Z.min_r in K by lia. exact (K _).
  Qed.

  

  Lemma a1A_u16a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 (wz (u8_val v P)) (wz (mv_frame_end v))
                                 y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16B) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A_A1_U16, A_A1_U16B in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a1A_u16b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b0w : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P * 256)) x11 b0w y13 y14
                                 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16C) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 b0w (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A_A1_U16B, A_A1_U16C in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep. zstep.
        rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a1A_u16c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b0 b1 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b0 < 256 -> 0 <= b1 < 256 ->
    (forall (y12 y13 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz ((b1 * 256 + b0) mod 16385)) x11 y12 y13
                                 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_DL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (b1 * 256)) x11 (wz b0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B0R B1R K. unfold A_A1_U16C, A_A1_DL in *.
    

    do 12 zstep.
    lazymatch goal with |- context [wz (Z.land (?e) 65535)] =>
      replace (Z.land e 65535) with ((b1 * 256 + b0) mod 16385)
        by (clear - B0R B1R; symmetry;
            rewrite ?(lor_shl8S b1 b0) by lia;
            assert (VR : 0 <= b1 * 256 + b0 < 65536) by lia;
            set (v := b1 * 256 + b0) in *; clearbody v; clear - VR;
            rewrite !Z.shiftl_mul_pow2 by lia; rewrite !Z.shiftr_div_pow2 by lia;
            assert (Q : (v * 2 ^ 48) mod 18446744073709551616 * 4294770688 / 2 ^ 64 mod 18446744073709551616 / 2 ^ 30
                        = v / 16385) by (Z.div_mod_to_equations; lia);
            rewrite !Q;
            assert (C : v / 16385 = 0 \/ v / 16385 = 1 \/ v / 16385 = 2 \/ v / 16385 = 3)
              by (Z.div_mod_to_equations; lia);
            change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
            destruct C as [C|[C|[C|C]]]; rewrite C;
            (lazymatch goal with |- context [Z.lor ?a ?b] =>
               let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
            Z.div_mod_to_equations; lia) end.
    exact (K _ _).
  Qed.

   
  Lemma a1A_dl : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lenw : word) (j8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rw_cells psegs m DL [CB 8 j8] ->
    rng RNG (S1 + 208) 8 -> rng RNG DL 8 ->
    (forall m', munch [(DL, DL + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' DL [C8 lenw] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) lenw x11 (wz DL) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_LV) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) lenw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_DL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H MI C192 CDL R192 RDL K. unfold A_A1_DL, A_A1_LV in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    pose proof (munch_refl [(FB + 32, FB + 32 + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a1A_lv : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nb : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= nb <= 8 ->
    (forall (m' : mem) (y10 y13 y14 : word), nb = 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz nb) (wz (mv_frame_end v)) y13 y14
                                 x15 x16 x17
                                 x18 (wz (u8_val v P mod 11 + -1)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_F2) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y10 y12 y13 y14 : word), nb <> 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz nb) y12 y13 y14
                                 x15 x16 x17
                                 x18 (wz (u8_val v P mod 11 + -1)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_T2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nb) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_LV) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS NBD K0 KN. unfold A_A1_LV, A_A1_F2, A_A1_T2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K0. rd_rwS v P KN.
      destruct (Z.eqb_spec ks 0) as [KZ|KNZ].
      + subst ks. zstep. brF_t0 G4.
        

        zstep. do 12 zstep.
        modk_fix20 b BR 11.
         
        zstep. zstep.
        destruct (Z.eq_dec nb 0) as [N0|N1].
        * brF_t G5. try clear G5.
          eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_f G5. try clear G5.
           
          zstep.
          eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. do 12 zstep.
        modk_fix20 b BR 11.
        zstep. zstep.
        destruct (Z.eq_dec nb 0) as [N0|N1].
        * brF_t G5. try clear G5.
          eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_f G5. try clear G5.
          zstep.
          eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. clear K2.
      rd_missS v P. rd_rwS v P K0. rd_rwS v P KN. change (0 mod 11 + -1) with (-1) in K0, KN.
      zstep. zstep.
      destruct (Z.eq_dec nb 0) as [N0|N1].
      + brF_f G5. try clear G5.
        eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + brF_t G5. try clear G5.
        eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a1A_f2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v -> mv_nbits v = 0 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_T2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_F2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK NZ0 K. unfold A_A1_F2, A_A1_T2 in *.
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold flag_fill_vmc in K. rewrite (proj2 (Z.eqb_eq (mv_nbits v) 0) NZ0) in K.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t K2. clear K2. zstep. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a1A_t2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (DI DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 < DI < 2^64 -> 0 < DO < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A_A1_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] ->
    ro_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (y11 y13 y14 : word), Z.land (mv_bits w) 1 <> 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz DO) y11 (wz DI) y13 y14 x15 x16 x17
                                 x18 x19 x20 x20 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_C2) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y11 y13 y14 : word), Z.land (mv_bits w) 1 = 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz DO) y11 (wz DI) y13 y14 x15 x16 x17
                                 x18 x19 x20 x20 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_C) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_T2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI BR NR RV FV DIR DOR S0 S1H C464 C448 CI CO R464 R448 RIMG KB1 KB0.
    unfold A_A1_T2, A_A1_C, A_A1_C2, A_A1_P514, A_A1_P51C, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LB : 0 <= Z.land (mv_bits w) 1 < 2).
    { pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E1. change (Z.ones 1) with 1 in E1. rewrite E1.
      change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. }
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep.
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
     
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in KB1, KB0 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [B0|B1].
    - brF_f G. try clear G.
      eapply KB0; [exact B0| vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t G. try clear G.
      eapply KB1; [exact B1| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.
End Seg.
