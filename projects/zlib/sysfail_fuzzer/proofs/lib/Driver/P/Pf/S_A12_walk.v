(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.         
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S12P_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xa98)).
Definition S12P_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0xaa8)).      
Definition S12P_RET_ZA : Z := (addr! (AddrPS.f_dsl_step + 0xac4)).      
Definition S12P_RET_DC : Z := (addr! (AddrPS.f_dsl_step + 0xad8)).      
Definition S12P_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0xaf0)).    
Definition S12P_RET_HPUT : Z := (addr! (AddrPS.f_dsl_step + 0x29f4)).   
Definition S12P_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).       
Definition S12P_FMT : Z := AddrPS.a_dsl_step_18.       

 
Lemma ps12_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall m', munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S12P_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_want_def) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S12P_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S12P_ENTRY, S12P_RET_WD in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma ps12_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S12P_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S12P_RET_ZA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 112)
                       x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS0 KC.
  unfold S12P_RET_WD, S12P_RET_ZA, S12P_EXIT in *.
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma ps12_s2 : forall (Q : machine_state -> Prop) (SP pv q : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= q < 2^64 ->
  (q = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S12P_EXIT) fc None m (seg_rom psegsS))) ->
  (q <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S12P_RET_DC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) (Z_to_bv 64 pv)
                       x12 x13 x14 x15 x16 x17 (Z_to_bv 64 q) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_deflateCopy) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_RET_ZA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros QR KS0 KC.
  unfold S12P_RET_ZA, S12P_RET_DC, S12P_EXIT in *.
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  - subst q. br_f B0. try clear B0. zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    zstep. zstep. zstep. exact (KC QNZ).
Qed.



Lemma ps12_s3 : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S12P_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 S12P_FMT) rc x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_RET_DC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S12P_RET_DC, S12P_RET_NOTE, S12P_FMT in *.
  do 6 zstep. exact K.
Qed.



Lemma ps12_s4 : forall (Q : machine_state -> Prop) (SP rcz q : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 hw] ->
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S12P_EXIT) fc None m (seg_rom psegsS))) ->
  (rcz = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S12P_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 3)
                       (Z_to_bv 64 q) hw x14 x15 x16 x17 (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_hput) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC MI HN KF KH.
  unfold S12P_RET_NOTE, S12P_RET_HPUT, S12P_EXIT in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact (KH eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (KF RNZ).
Qed.

 
Lemma ps12_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S12P_RET_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S12P_RET_HPUT, S12P_EXIT in *.
  zstep. exact K.
Qed.
