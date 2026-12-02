(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A15_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_T8_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1474)).      
Definition S_T8_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x1484)).     
Definition S_T8_RET_RS : Z := (addr! (AddrPS.f_dsl_step + 0x14c0)).     
Definition S_T8_HS_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x14dc)).    
Definition S_T8_HS_MISS : Z := (addr! (AddrPS.f_dsl_step + 0x14f0)).    
Definition S_T8_HS_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0x3638)).    
Definition S_T8_ZA : Z := (addr! (AddrPS.f_dsl_step + 0x363c)).         
Definition S_T8_RET_ZA : Z := (addr! (AddrPS.f_dsl_step + 0x3648)).     
Definition S_T8_RET_F1 : Z := (addr! (AddrPS.f_dsl_step + 0x3658)).     
Definition S_T8_RET_U32 : Z := (addr! (AddrPS.f_dsl_step + 0x3664)).    
Definition S_T8_RET_F2 : Z := (addr! (AddrPS.f_dsl_step + 0x36c0)).     
Definition S_T8_RET_F3 : Z := (addr! (AddrPS.f_dsl_step + 0x36cc)).     
Definition S_T8_RET_TK : Z := (addr! (AddrPS.f_dsl_step + 0x36e0)).     
Definition S_T8_RET_ZB : Z := (addr! (AddrPS.f_dsl_step + 0x36fc)).     
Definition S_T8_XST : Z := (addr! (AddrPS.f_dsl_step + 0x3718)).        
Definition S_T8_NAMEF : Z := (addr! (AddrPS.f_dsl_step + 0x3720)).      
Definition S_T8_RET_F4 : Z := (addr! (AddrPS.f_dsl_step + 0x3728)).     
Definition S_T8_RET_CS1 : Z := (addr! (AddrPS.f_dsl_step + 0x3738)).    
Definition S_T8_COMMF : Z := (addr! (AddrPS.f_dsl_step + 0x373c)).      
Definition S_T8_RET_F5 : Z := (addr! (AddrPS.f_dsl_step + 0x3744)).     
Definition S_T8_RET_CS2 : Z := (addr! (AddrPS.f_dsl_step + 0x3754)).    
Definition S_T8_DSH : Z := (addr! (AddrPS.f_dsl_step + 0x3758)).        
Definition S_T8_RET_DSH : Z := (addr! (AddrPS.f_dsl_step + 0x3764)).    
Definition S_T8_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x37a0)).   
Definition S_T8_FMT : Z := AddrPS.a_dsl_step_99.                         

Lemma S_T8_ENTRY_arm : S_T8_ENTRY = S_ARM_ENTRY 8.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma t8_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_want_def) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold S_T8_ENTRY, S_T8_RET_WD in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
Lemma land_lt512 : forall x k, 0 <= x -> 0 <= k < 512 -> 0 <= Z.land x k < 512.
Proof.
  intros x k Hx Hk.
  assert (E : Z.land x k = Z.land (Z.land x k) (Z.ones 9)).
  { rewrite <- Z.land_assoc. f_equal. rewrite Z.land_ones by lia. change (2 ^ 9) with 512.
    symmetry. apply Z.mod_small. exact Hk. }
  rewrite E, Z.land_ones by lia. change (2 ^ 9) with 512. apply Z.mod_pos_bound. lia.
Qed.

 
 
 
Lemma t8_s1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= hnv < 2^64 -> rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
   
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (forall (y10 y11 : word), pv <> 0 -> (Z.land hnv 256 = 0 \/ Z.land hnv 240 < 80) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) y10 y11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_ZA) fc None m (seg_rom psegsS))) ->
   
  (forall (y11 : word), pv <> 0 -> Z.land hnv 256 <> 0 -> 80 <= Z.land hnv 240 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_RS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) y11 x12 x13
                      x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_deflateReset) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR HNR HN KS KZ KR. unfold S_T8_RET_WD, S_T8_RET_RS, S_T8_ZA, S_DEPI in *.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. apply KS. reflexivity.
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    pose proof (land_lt512 hnv 256 ltac:(lia) ltac:(lia)) as RA.
    remember (Z.land hnv 256) as a256 eqn:EA.
    destruct (Z.eq_dec a256 0) as [AZ|ANZ].
    + br_f B1. try clear B1.
       
      zstep. eapply KZ; [exact PNZ| left; lia].
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep.
      pose proof (land_lt512 hnv 240 ltac:(lia) ltac:(lia)) as RB.
      remember (Z.land hnv 240) as a240 eqn:EB.
      destruct (Z.ltb_spec a240 80) as [BL|BG].
      * br_f B2. try clear B2.
         
        zstep. eapply KZ; [exact PNZ| right; lia].
      * br_t B2. try clear B2.
         
        zstep. zstep. eapply KR; [exact PNZ| lia| lia].
Qed.

 
 
 
Definition hn_clr (hnv : Z) : Z := Z.land hnv 18446744073709551359.    

Lemma t8_rsback : forall (Q : machine_state -> Prop) (SP vA hnv rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> 0 <= vA -> vA + 648 <= 2^64 ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (rcz = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 (hn_clr hnv))
                      (Z_to_bv 64 16) (Z_to_bv 64 3) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_HS_LOOP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_RS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC HNR VA0 VAB HN KF KO. unfold S_T8_RET_RS, S_T8_HS_LOOP, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. br_t B0. try clear B0.
     
    do 5 zstep.
    first [ (apply KO; reflexivity)
          | (unfold hn_clr; apply KO; reflexivity) ].
  - br_f_by B0 ltac:(first [ apply (mod64_nzS rcz); [lia| exact R0| exact B0]
                           | apply (land64_nzS rcz); [lia| exact R0| exact B0] ]). all: try clear B0.
     
    zstep. apply KF. exact R0.
Qed.

 
 
 
Lemma t8_za : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_ZA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_ZA, S_T8_RET_ZA in *.
   
  zstep. zstep. zstep. exact K.
Qed.

Lemma t8_hsjoin : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 1) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_HS_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_HS_JOIN in *.
   
  zstep. apply t8_za. exact K.
Qed.

 
 
 
Lemma t8_zaback : forall (Q : machine_state -> Prop) (pS : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pS < 2^64 ->
  (pS = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pS) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pS <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F1) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pS) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_ZA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PR KS KT. unfold S_T8_RET_ZA, S_T8_RET_F1, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pS 0) as [PZ|PNZ].
  - subst pS. br_t B0. try clear B0. apply KS. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. apply KT. exact PNZ.
Qed.

 
 
 
Lemma t8_f1back : forall (Q : machine_state -> Prop) (pS : Z) (wf w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (pS + AddrPS.o_gz_header__text) [C4 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__text) [C4 wf] -> munch [(pS, pS + 4)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_u32) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wf x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_F1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB MI W0 K. unfold S_T8_RET_F1, S_T8_RET_U32 in *.
  pose proof (munch_refl [(pS, pS + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 


 
Lemma t8_u32back : forall (Q : machine_state -> Prop) (vA pS : Z) (v : vmc) (P : list byte) (wt w8 w16 w20 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  0 < pS -> pS + 80 <= 2^64 -> (pS + 80 <= vA \/ vA + VSIZE <= pS) ->
  (mv_prog v + mv_prog_len v <= pS \/ pS + 80 <= mv_prog v) ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__time) [C8 w8] ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__xflags) [C4 w16; C4 w20] ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     VAT psegsS m' vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__time) [C8 wt] ->
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__xflags)
       [C4 (Z_to_bv 64 (u8_val (set_pc v (u8_pc v)) P)); C4 (Z_to_bv 64 (u8_val v P))] ->
     munch [(pS + 8, pS + 24); (vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F2) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) y11 y12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 wt x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_U32) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE P0 PB80 SEPV SEPP WT WX K.
  unfold S_T8_RET_U32, S_T8_RET_F2 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(pS + 8, pS + 24); (vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f B1. try clear B1.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
     
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep. zstep. zstep.
    assert (U0 : u8_val v P = bv_unsigned b0) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB0).
    assert (UP0 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    + br_f B2. try clear B2.
       
      zstep. zstep. zstep. zstep.
      try replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
      destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
       
      zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
      zstep. zstep. zstep. zstep.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = bv_unsigned b1).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). exact ZB1. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 2).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). lia. }
      rewrite U1, U0, UP1, UP0 in K.
      eapply K; [vat_close; eassumption| eassumption ..].
    + br_t B2. try clear B2.
       
      zstep. zstep. zstep. zstep.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 1).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      rewrite U1, U0, UP1, UP0 in K.
      eapply K; [vat_close; eassumption| eassumption ..].
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep. br_t B2. try clear B2.
     
    zstep. zstep. zstep. zstep.
    assert (U0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (UP0 : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
    { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v).
    { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    rewrite U1, U0, UP1, UP0 in K.
    eapply K; [vat_close; eassumption| eassumption ..].
Qed.

 
 
 
Lemma t8_f2back : forall (Q : machine_state -> Prop) (pS : Z) (wf w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (pS + AddrPS.o_gz_header__hcrc) [C4 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__hcrc) [C4 wf] -> munch [(pS + 68, pS + 72)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F3) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wf x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_F2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB MI W0 K. unfold S_T8_RET_F2, S_T8_RET_F3 in *.
  pose proof (munch_refl [(pS + 68, pS + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma t8_f3back : forall (Q : machine_state -> Prop) (SP fz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> 0 <= fz < 2^64 ->
  (fz = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_NAMEF) fc None m (seg_rom psegsS))) ->
  (fz <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_TK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 256) (Z_to_bv 64 (SP + 64))
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_take) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_F3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB FR KN KT. unfold S_T8_RET_F3, S_T8_RET_TK, S_T8_NAMEF in *.
   
  zstep.
  destruct (Z.eq_dec fz 0) as [FZ|FNZ].
  - subst fz. br_t B0. try clear B0. apply KN. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep.
    apply KT; exact FNZ.
Qed.

 


 
Lemma t8_tkback : forall (Q : machine_state -> Prop) (SP len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> 0 <= len < 2^64 ->
  rw_cells psegsS m (SP + 64) [C8 (Z_to_bv 64 len)] ->
  (65536 < len ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) x10 (Z_to_bv 64 65536) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_NAMEF) fc None m (seg_rom psegsS))) ->
  (len <= 65536 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_ZB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) x8 (Z_to_bv 64 len) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_TK) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB LR LN KB KZ. unfold S_T8_RET_TK, S_T8_RET_ZB, S_T8_NAMEF in *.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec 65536 len) as [BIG|SMALL].
  - br_t B0. try clear B0.
    apply KB; exact BIG.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep.
    apply KZ; exact SMALL.
Qed.

 


 
Lemma t8_zbback : forall (Q : machine_state -> Prop) (bz len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= bz < 2^64 -> 0 <= len < 2^64 ->
  (bz = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) (Z_to_bv 64 bz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_NAMEF) fc None m (seg_rom psegsS))) ->
  (bz <> 0 -> len = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) (Z_to_bv 64 bz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 (Z_to_bv 64 bz) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_XST) fc None m (seg_rom psegsS))) ->
  (bz <> 0 -> len <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_XST) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) (Z_to_bv 64 bz) x21 (Z_to_bv 64 len) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 (Z_to_bv 64 bz) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 len) (Z_to_bv 64 bz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_ZB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros BR LR KN KX KM. unfold S_T8_RET_ZB, S_T8_NAMEF, S_T8_XST in *.
   
  zstep.
  destruct (Z.eq_dec bz 0) as [BZ|BNZ].
  - subst bz. br_t B0. try clear B0. apply KN. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep.
    destruct (Z.eq_dec len 0) as [LZ|LNZ].
    + subst len. br_t B1. try clear B1.
      apply KX; [exact BNZ| reflexivity].
    + br_f B1. try clear B1.
       
      zstep. zstep. zstep. zstep.
      apply KM; [exact BNZ| exact LNZ].
Qed.

 
 
 
Lemma t8_xst : forall (Q : machine_state -> Prop) (pS : Z) (w24 w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__extra) [C8 w24] -> rw_cells psegsS m (pS + AddrPS.o_gz_header__extra_len) [C4 w32] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__extra) [C8 x22] -> rw_cells psegsS m' (pS + AddrPS.o_gz_header__extra_len) [C4 x9] ->
     munch [(pS + 24, pS + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_NAMEF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_XST) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB MI W24 W32 K. unfold S_T8_XST, S_T8_NAMEF in *.
  pose proof (munch_refl [(pS + 24, pS + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma t8_namef : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F4) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_NAMEF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_NAMEF, S_T8_RET_F4 in *.
   
  zstep. zstep. exact K.
Qed.

Lemma t8_commf : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F5) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_COMMF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_COMMF, S_T8_RET_F5 in *.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma t8_f4back : forall (Q : machine_state -> Prop) (fz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fz < 2^64 ->
  (fz = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_COMMF) fc None m (seg_rom psegsS))) ->
  (fz <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_CS1) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_cstr) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_F4) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR KN KC. unfold S_T8_RET_F4, S_T8_RET_CS1, S_T8_COMMF in *.
   
  zstep.
  destruct (Z.eq_dec fz 0) as [FZ|FNZ].
  - subst fz. br_t B0. try clear B0. apply KN. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. apply KC. exact FNZ.
Qed.

Lemma t8_f5back : forall (Q : machine_state -> Prop) (fz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fz < 2^64 ->
  (fz = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_DSH) fc None m (seg_rom psegsS))) ->
  (fz <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_CS2) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_cstr) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_F5) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR KN KC. unfold S_T8_RET_F5, S_T8_RET_CS2, S_T8_DSH in *.
   
  zstep.
  destruct (Z.eq_dec fz 0) as [FZ|FNZ].
  - subst fz. br_t B0. try clear B0. apply KN. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. apply KC. exact FNZ.
Qed.

 


 
Lemma t8_cs1back : forall (Q : machine_state -> Prop) (pS : Z) (wn w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (pS + AddrPS.o_gz_header__name) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__name) [C8 wn] -> munch [(pS + 40, pS + 48)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wn x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_COMMF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wn x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_CS1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB MI W0 K. unfold S_T8_RET_CS1, S_T8_COMMF in *.
  pose proof (munch_refl [(pS + 40, pS + 48)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
  eapply K; eassumption.
Qed.

Lemma t8_cs2back : forall (Q : machine_state -> Prop) (pS : Z) (wc w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (pS + AddrPS.o_gz_header__comment) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (pS + AddrPS.o_gz_header__comment) [C8 wc] -> munch [(pS + 56, pS + 64)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wc x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_T8_DSH) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 wc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_CS2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB MI W0 K. unfold S_T8_RET_CS2, S_T8_DSH in *.
  pose proof (munch_refl [(pS + 56, pS + 64)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma t8_dsh : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_DSH) x2 x3 x4 x5 x6 x7 x8 x9 x18 x20 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_deflateSetHeader) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_DSH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_DSH, S_T8_RET_DSH in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 


 
 
Lemma wb_lbu64S : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = wbS hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma wb_lbu64Sm : forall hnv, bv_unsigned (Z_to_bv 8 hnv) mod 18446744073709551616 + -64 = wbS hnv.
Proof.
  intros hnv. rewrite <- (wb_lbu64S hnv). f_equal. apply Z.mod_small.
  pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 hnv)) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
 
Lemma snez_nnS : forall p, 0 <= p -> Z.b2z (0 <? p) = (if p =? 0 then 0 else 1).
Proof.
  intros p R. destruct (Z.eqb_spec p 0) as [->|NE]; [reflexivity|].
  destruct (Z.ltb_spec 0 p); [reflexivity| lia].
Qed.

Lemma t8_dshback : forall (Q : machine_state -> Prop) (SP pS hnv xl pn pc hc rcz : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> 0 < pS -> pS + 80 <= 2^64 -> mem_inv psegsS m ->
  -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> 0 <= xl < 2^31 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= hc < 2^31 ->
  rw_cells psegsS m SP [C8 w0] ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__extra_len) [C4 (Z_to_bv 64 xl)] ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__name) [C8 (Z_to_bv 64 pn)] ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__comment) [C8 (Z_to_bv 64 pc)] ->
  rw_cells psegsS m (pS + AddrPS.o_gz_header__hcrc) [C4 (Z_to_bv 64 hc)] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' SP [C8 (Z_to_bv 64 rcz)] -> munch [(SP, SP + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 S_T8_FMT)
                      (Z_to_bv 64 (wbS hnv)) (Z_to_bv 64 xl) (Z_to_bv 64 (if pn =? 0 then 0 else 1)) (Z_to_bv 64 (if pc =? 0 then 0 else 1))
                      (Z_to_bv 64 hc) x19 x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_DSH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB P0 PB MI RC HNR XLR PNR PCR HCR W0 HN WXL WN WC WH K.
  unfold S_T8_RET_DSH, S_T8_RET_NOTE, S_T8_FMT in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
   
  pose proof (rw_cells_C8_loS _ _ _ HN) as HN1. zstep. clear HN1 HN.
   
  zstep. try (rewrite (sx32_small xl) by lia).
   
  zstep. zstep.
   
  zstep. try (rewrite (sx32_small hc) by lia).
  clear WXL WN WC WH.
   
  zstep.
  first [ rewrite wb_lbu64S | rewrite wb_lbu64Sm ].
   
  zstep. zstep.
  rewrite (snez_nnS pn) by lia. rewrite (snez_nnS pc) by lia.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma t8_post : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_T8_RET_NOTE, S_DEPI in *.
   
  zstep.
  first [ rewrite (snez_rcSm rcz) by lia | rewrite (snez_rcSl rcz) by lia ].
  exact K.
Qed.

 


 
Lemma t8_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 3 old old n = None ->
  rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
  mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y10 y12 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 n) y12 (Z_to_bv 64 3) y14 x15 x16 x17
                      (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_T8_HS_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j))
                   (Z_to_bv 64 3) x14 x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 S_T8_HS_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
  unfold S_T8_HS_LOOP, S_T8_HS_JOIN in *. unfold VSIZE in VB.
  pose proof (wmono_refl psegsS m) as WM.
  destruct (hslot_openS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
  destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
  remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
  replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
  pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
   
  assert (NEXT : forall x14' : word, ((kj =? 3) && (pj =? old))%bool = false ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x14'
                       x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x14f0))) fc None m (seg_rom psegsS))).
  { intros x14' MISS.
    pose proof (hset_updS_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
     
    zstep. zstep. zstep.
    destruct (Nat.eq_dec j 15) as [J15|JLT].
    - br_f K9. try clear K9.
       
      zstep.
      apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_missS; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
    - br_t K9. try clear K9.
      first [ replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia
            | replace (hA + 16 + 24) with (vA + 208 + 24 * Z.of_nat (S j)) by lia
            | (match goal with |- ?G => idtac "T8_HS_PTR_FORM" G end; fail 1) ].
      first [ replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia
            | replace (16 - Z.of_nat j - 1) with (16 - Z.of_nat (S j)) by lia
            | (match goal with |- ?G => idtac "T8_HS_CNT_FORM" G end; fail 1) ].
      eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
   
  zstep. rewrite (sx32_small kj) by lia.
  zstep.
  destruct (Z.eq_dec kj 3) as [EK|NK].
  2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
  br_f K1. try clear K1.
   
  zstep. zstep.
  destruct (Z.eq_dec pj old) as [EP|NP].
  2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
  br_f K2. try clear K2. subst kj pj.
   
  pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
  zstep. zstep.
  destruct KEEP as (VLO & VPRE & VPOST & VHI).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM' end | idtac "noWM"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI' end | idtac "noMI"]
  end.
  apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
  subst hA. eapply (hslot_close_hitS m _ vA v j pre post 3 old n nj); try eassumption.
  all: try (unfold VSIZE; lia).
  all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
Qed.

 
Lemma t8_hset : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y10 y12 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 n) y12 (Z_to_bv 64 3) y14 x15 x16 x17
                      (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_T8_HS_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 n) (Z_to_bv 64 16) (Z_to_bv 64 3) x14 x15 x16 x17
                   (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 S_T8_HS_LOOP) fc None m (seg_rom psegsS)).
Proof.
  intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
  destruct (proj1 (VAT_hsplit psegsS m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
  replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
  change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
  apply (t8_hset_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
Qed.
