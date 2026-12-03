(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_GQ_ERR : Z := AddrPS.f_gzerror.    

 
 
 
Definition S53_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x2e8)).        
Definition S53_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x2f8)).     
Definition S53_RET_OFF : Z := (addr! (AddrPS.f_dsl_step + 0x308)).      
Definition S53_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x31c)).      
Definition S53_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x334)).     
Definition S_GQ_OFF : Z := AddrPS.f_gzoffset.
Definition S_FMT_GZ_OFFSET : Z := AddrPS.a_dsl_step_8.                  

Lemma S53_ENTRY_arm : S53_ENTRY = S_ARM_ENTRY 53.
Proof. vm_compute. reflexivity. Qed.

 
Lemma sx32_s32W : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma s53_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S53_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S53_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S53_ENTRY, S53_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s53_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S53_RET_OFF) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_OFF) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S53_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S53_RET_HGET, S53_RET_OFF, S_GQ_OFF, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s53_s2 : forall (Q : machine_state -> Prop) (r : word) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S53_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x18 (Z_to_bv 64 (sp + 112))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S53_RET_OFF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S53_RET_OFF, S53_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
   
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma s53_s3 : forall (Q : machine_state -> Prop) (r q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S53_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x8 (Z_to_bv 64 S_FMT_GZ_OFFSET) r
                   (Z_to_bv 64 e) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S53_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S53_RET_ERR, S53_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_OFFSET in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s53_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S52_RET_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S53_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S53_RET_NOTE, S52_RET_NOTE in *.
   
  zstep. exact K.
Qed.

 
 
 
Definition S57_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1830)).       
Definition S57_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x1840)).    
Definition S57_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x1854)).     
Definition S57_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x186c)).    
Definition S57_RET_STRLEN : Z := (addr! (AddrPS.f_dsl_step + 0x1880)).  
Definition S57_E1 : Z := (addr! (AddrPS.f_dsl_step + 0x1894)).                                      
Definition S_GQ_STRLEN : Z := AddrPS.f_strlen.
Definition S_FMT_GZ_ERROR : Z := AddrPS.a_dsl_step_35.                  
Definition S_LBL_MSG : Z := AddrPS.a_dsl_step_36.                       

Lemma S57_ENTRY_arm : S57_ENTRY = S_ARM_ENTRY 57.
Proof. vm_compute. reflexivity. Qed.

 
Lemma s57_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S57_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S57_ENTRY, S57_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s57_s1 : forall (Q : machine_state -> Prop) (pv sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     (pv = 0 ->
        evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS)))
     /\ (pv <> 0 ->
        evt psegsS Q (MS (mkR (Z_to_bv 64 S57_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 (sp + 112))
                         x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS)))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR CQ MI K. unfold S57_RET_HGET, S57_RET_ERR, S_GQ_ERR, S_DEPI in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
  idtac "S57_S1_AFTER_SW".
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => destruct (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) as [KS KC] end.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s57_s2 : forall (Q : machine_state -> Prop) (r : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S57_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x8 (Z_to_bv 64 S_FMT_GZ_ERROR)
                   (Z_to_bv 64 e) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S57_RET_ERR, S57_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_ERROR in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s57_s3 : forall (Q : machine_state -> Prop) (P sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= P < 2^64 -> - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  (P = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 P) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (P <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S57_RET_STRLEN) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 P) (Z_to_bv 64 P)
                      x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 e) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_STRLEN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 P) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PR IE CQ KS KC. unfold S57_RET_NOTE, S57_RET_STRLEN, S_GQ_STRLEN, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec P 0) as [PZ|PNZ].
  - subst P. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. rewrite (sx32_s32W e IE). zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s57_s4 : forall (Q : machine_state -> Prop) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_LBL_MSG) x18 x13 n x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_E1) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S57_RET_STRLEN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S57_RET_STRLEN, S57_E1, S_LBL_MSG in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.
