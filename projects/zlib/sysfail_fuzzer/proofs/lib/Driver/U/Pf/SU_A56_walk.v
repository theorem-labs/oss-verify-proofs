(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition SU56_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x3fc)).        
Definition SU56_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x40c)).     
Definition SU56_RET_CLR : Z := (addr! (AddrUS.f_dsl_step + 0x41c)).      
Definition SU56_RET_ERR : Z := (addr! (AddrUS.f_dsl_step + 0x42c)).      
Definition SU56_RET_EOF : Z := (addr! (AddrUS.f_dsl_step + 0x438)).      
Definition SU56_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2328)).    
Definition SU56_RC0 : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).         
Definition SU_GQ_HGET : Z := AddrUS.f_dsl_hget.
Definition SU_GQ_CLR : Z := AddrUS.f_gzclearerr.
Definition SU_GQ_ERR : Z := AddrUS.f_gzerror.
Definition SU_GQ_EOF : Z := AddrUS.f_gzeof.
Definition SU_GQ_NOTE : Z := AddrUS.f_dsl_note.
Definition SU_FMT_GZ_CLEARERR : Z := AddrUS.a_dsl_step_12.               
Definition SU56_E_OFF : Z := 128.                                        

Lemma SU56_ENTRY_arm : SU56_ENTRY = SU_ARM_ENTRY 56.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su56_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU56_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_GQ_HGET) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU56_ENTRY, SU56_RET_HGET, SU_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su56_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU56_RET_CLR) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_GQ_CLR) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KS KC. unfold SU56_RET_HGET, SU56_RET_CLR, SU_GQ_CLR, SU_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma su56_s2 : forall (Q : machine_state -> Prop) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m (sp + 128) [C4 w] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (sp + 128) [C4 (Z_to_bv 64 0)] -> munch [(sp + 128, sp + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU56_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (sp + 128))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_GQ_ERR) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_RET_CLR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CQ MI K. unfold SU56_RET_CLR, SU56_RET_ERR, SU_GQ_ERR in *.
  pose proof (munch_refl [(sp + 128, sp + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su56_s3 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsUS m (sp + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU56_RET_EOF) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e) x18 x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_GQ_EOF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_RET_ERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros IE CQ K. unfold SU56_RET_ERR, SU56_RET_EOF, SU_GQ_EOF in *.
   
  zstep. rewrite (sx32_small e IE).
   
  zstep. zstep. exact K.
Qed.



Lemma su56_s4 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU56_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU_FMT_GZ_CLEARERR) x9 r
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_GQ_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_RET_EOF) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU56_RET_EOF, SU56_RET_NOTE, SU_GQ_NOTE, SU_FMT_GZ_CLEARERR in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su56_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU56_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU56_RET_NOTE, SU_DEPI in *.
   
  zstep. zstep. zstep. exact K.
Qed.
