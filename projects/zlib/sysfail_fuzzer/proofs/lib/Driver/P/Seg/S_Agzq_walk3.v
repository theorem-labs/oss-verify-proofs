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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S56_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x3b0)).        
Definition S56_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x3c0)).     
Definition S56_RET_CLR : Z := (addr! (AddrPS.f_dsl_step + 0x3d0)).      
Definition S56_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x3e0)).      
Definition S56_RET_EOF : Z := (addr! (AddrPS.f_dsl_step + 0x3ec)).      
Definition S56_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1da4)).    
Definition S_GQ_CLR : Z := AddrPS.f_gzclearerr.
Definition S_FMT_GZ_CLEARERR : Z := AddrPS.a_dsl_step_10.               

Lemma S56_ENTRY_arm : S56_ENTRY = S_ARM_ENTRY 56.
Proof. vm_compute. reflexivity. Qed.

 
Lemma s56_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S56_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S56_ENTRY, S56_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s56_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S56_RET_CLR) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_CLR) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S56_RET_HGET, S56_RET_CLR, S_GQ_CLR, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s56_s2 : forall (Q : machine_state -> Prop) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S56_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (sp + 112))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_RET_CLR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S56_RET_CLR, S56_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s56_s3 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S56_RET_EOF) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e) x18 x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_EOF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S56_RET_ERR, S56_RET_EOF, S_GQ_EOF in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. exact K.
Qed.



Lemma s56_s4 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S56_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_CLEARERR) x9 r
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_RET_EOF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S56_RET_EOF, S56_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_CLEARERR in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s56_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S56_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S56_RET_NOTE in *.
   
  zstep.
  change (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x35e8))) with (Z_to_bv 64 S_GQ_RC0).
  apply s_rc0. exact K.
Qed.
